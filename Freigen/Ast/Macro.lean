module

public import Freigen.Ast.Loop
public meta import Lean

public meta section

/-!
The lifting macro: `lift_program foo := src using [helpers…] ops [wrappers…]`
translates the source program `src` into an AST program `foo.ast`, together
with `foo.cert`, its program certificate against `src`.

The source is read as elaborated. The traversal handles the structural forms
directly: bind, return, `let`, and join points. Everything else is
dispatched through a table from source head symbol to certificate rule. An entry
is data: a source pattern, the rule and its tail-position variant, and the
rule's arguments as functions of the pattern variables. Applying an entry is
the same for every entry: match the pattern, bind operands that are not
variables first, instantiate the rule, and discharge its premises by emitting
holes and the continuation recursively.

Only the certificate is built. The AST is read off the certificate's
conclusion, where it appears specialized to the evaluator's instance, and
generalized back over the variable type.

Without a lift, sources are over a language's own operations and lifted with
the identity lift; listed operation wrappers are unfolded to raw operations.
With a lift (`via ℓ`, for `ℓ : … → Lift L M`), sources are over the lift's
source operations and may take its parameters; the certificate is stated for
all of them. Rules for the source's operations and primitives, and the
language's base types, are registered with `@[lift_rule ℓ]` and
`@[lift_base ℓ]`. A rule's
source pattern is read off its conclusion: `src >>= tk` for an operation
followed by code, `src` alone in tail position, `tk v` for a value `v`.
Helpers and the entry point take one argument. A helper may also be a pure definition (not a
computation), of one argument or none (a constant): it becomes a definition returning its
value, defined in the entry point's context, and its uses are values, certified at the
definition's value so the source's facts about it stay available.

Source values of object types are AST values. Values of other types
(proofs of `Prop`s, values paired with proofs) are represented by their
erasure: a source type is reflected into the lift's representation of it
(`Lift.Rep`, indexed by the AST type and the source type), and the erasure
at the representation relates the two. The certificate states the
representation of the entry point's result. Source variables of such types
have no AST variable of their own: their representative is their erasure (an
atom, a
value bound first, or a premise's AST value), and a projection that equals
it (`w.val`) is replaced by it throughout the source.

Values are bound by `let`, so the source's proofs about them (a bounds
check's outcome) stay valid.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

/-! ## Registration -/

/-- What a declaration registered for a language is. -/
inductive RegKind
/-- A certificate rule. -/
| rule
/-- A base type, possibly with parameters. -/
| base
deriving BEq, Inhabited

structure Registered where
  lift : Name
  decl : Name
  kind : RegKind
  deriving Inhabited

initialize registeredExt : SimplePersistentEnvExtension Registered (Array Registered) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- The declarations of a kind registered for `lift`. -/
def registered (lift : Name) (kind : RegKind) : CoreM (Array Name) := do
  return (registeredExt.getState (← getEnv)).filterMap fun r =>
    if r.lift == lift && r.kind == kind then some r.decl else none

/-- `@[lift_rule ℓ]`: a certificate rule the macro applies when lifting by
`ℓ`. -/
syntax (name := lift_rule) "lift_rule " ident : attr
/-- `@[lift_base ℓ]`: a base type of the language `ℓ` lifts into, possibly with
parameters; source types are reflected into it by unification. -/
syntax (name := lift_base) "lift_base " ident : attr


/-! ## Rule instances -/

/-- A rule constant applied to metavariables for all its arguments. -/
structure RuleInst where
  name : Name
  term : Lean.Expr
  args : Array (Name × Lean.Expr × BinderInfo)
  concl : Lean.Expr

def RuleInst.new (c : Name) : MetaM RuleInst := do
  let ci ← getConstInfo c
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut ty := ci.type.instantiateLevelParams ci.levelParams us
  let mut term := mkConst c us
  let mut args := #[]
  repeat
    let .forallE n d b bi := ty | break
    let m ← mkFreshExprMVar d
    args := args.push (n, m, bi)
    term := mkApp term m
    ty := b.instantiate1 m
  return { name := c, term, args, concl := ty }

def RuleInst.arg (r : RuleInst) (n : Name) : MetaM Lean.Expr := do
  let some (_, m, _) := r.args.find? (·.1 == n) |
    throwError "lift: rule `{r.name}` has no argument `{n}`"
  return m

/-- Set a named argument, checking its type. -/
def RuleInst.set (r : RuleInst) (n : Name) (v : Lean.Expr) : MetaM Unit := do
  let m ← r.arg n
  unless ← isDefEq m v do
    throwError "lift: argument `{n}` of `{r.name}`{indentExpr v}\nhas type{indentExpr (← inferType v)}\n\
      but is expected to have type{indentExpr (← instantiateMVars (← inferType m))}"

/-- Synthesize the instance arguments whose types are known. -/
def RuleInst.synthInstances (r : RuleInst) : MetaM Unit := do
  for (_, m, bi) in r.args do
    if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← inferType m)
      unless ty.hasExprMVar do
        unless ← isDefEq m (← synthInstance ty) do
          throwError "lift: instance mismatch in `{r.name}`"

def RuleInst.finish (r : RuleInst) : MetaM Lean.Expr := do
  r.synthInstances
  let t ← instantiateMVars r.term
  if t.hasExprMVar then
    let missing ← r.args.filterMapM fun (n, m, _) => do
      return if (← instantiateMVars m).hasExprMVar then some n else none
    throwError "lift: could not determine the arguments {missing.toList} of `{r.name}`"
  return t

/-- Apply a rule to named arguments; the others are inferred. -/
def mkRule (c : Name) (args : List (Name × Lean.Expr)) : MetaM Lean.Expr := do
  let r ← RuleInst.new c
  for (n, v) in args do
    r.set n v
    r.synthInstances
  r.finish

/-! ## The language -/

/-- The language a program is lifted into, its model, and the lift. -/
structure Lang where
  L : Lean.Expr
  model : Lean.Expr
  /-- Registered base types: constants of the language's `Base`, or functions
  into it. -/
  bases : Array Name := #[]
  /-- The lift: how source values and operations are represented. -/
  lift : Lean.Expr

def Lang.base (l : Lang) : Lean.Expr := mkApp (mkConst ``Language.Base) l.L
def Lang.tp (l : Lang) : Lean.Expr := mkApp (mkConst ``Language.Tp) l.L
/-- The values of an object type in the model. -/
def Lang.val (l : Lang) (tp : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``Language.Model.V) l.L l.model tp
def Lang.tpC (l : Lang) (c : Name) : Lean.Expr := mkApp (mkConst c) l.base
def Lang.dataC (l : Lang) (c : Name) : Lean.Expr := mkApp (mkConst c) l.base

/-- Whether `ty` is the type of values of some object type: a variable of it
stands for an AST variable. -/
def isValType (ty : Lean.Expr) : Bool :=
  ty.isAppOf ``Language.Model.V || ty.isAppOf ``Tp.denote

/-! ## Types and shapes -/

/-- Reflect `ty` into a base type of the language, by unifying it with the
values of each registered base type. -/
def reflectBase (l : Lang) (ty : Lean.Expr) : MetaM (Option Lean.Expr) := do
  for b in l.bases do
    let c ← mkConstWithFreshMVarLevels b
    let (args, _, _) ← forallMetaTelescopeReducing (← inferType c)
    let bv := mkAppN c args
    if ← isDefEq (l.val (mkApp (l.tpC ``Tp.base) bv)) ty then
      let bv ← instantiateMVars bv
      unless bv.hasExprMVar do return some bv
  return none

partial def reflectTp (l : Lang) (ty : Lean.Expr) : MetaM Lean.Expr := do
  if let some b ← reflectBase l ty then return mkApp (l.tpC ``Tp.base) b
  let ty ← whnf ty
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``UInt32, #[] => throwError "lift: `UInt32` is not supported yet; use `BitVec 32`"
  | some ``BitVec, #[n] => return mkApp (l.tpC ``Tp.int) n
  | some ``Bool, #[] => return l.tpC ``Tp.bool
  | some ``PUnit, #[] => return l.tpC ``Tp.unit
  | some ``Prod, #[a, b] =>
    return mkApp2 (l.tpC ``Tp.prod) (← reflectTp l a) (← reflectTp l b)
  | some ``Array, #[a] => return mkApp (l.tpC ``Tp.array) (← reflectTp l a)
  | some ``Vector, #[a, n] => return mkApp2 (l.tpC ``Tp.vec) n (← reflectTp l a)
  | _, _ => throwError "lift: unsupported type{indentExpr ty}"

partial def reflectData (l : Lang) (ty : Lean.Expr) : MetaM Lean.Expr := do
  if let some b ← reflectBase l ty then
    return mkApp (l.dataC ``DataTp.base) b
  let ty ← whnf ty
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``UInt32, #[] => throwError "lift: `UInt32` is not supported yet; use `BitVec 32`"
  | some ``BitVec, #[n] => return mkApp (l.dataC ``DataTp.int) n
  | some ``Bool, #[] => return l.dataC ``DataTp.bool
  | some ``PUnit, #[] => return l.dataC ``DataTp.unit
  | some ``Prod, #[a, b] =>
    return mkApp2 (l.dataC ``DataTp.prod) (← reflectData l a) (← reflectData l b)
  | some ``Array, #[a] => return mkApp (l.dataC ``DataTp.array) (← reflectData l a)
  | some ``Vector, #[a, n] => return mkApp2 (l.dataC ``DataTp.vec) n (← reflectData l a)
  | _, _ => throwError "lift: not a data type{indentExpr ty}"

def isObjType (l : Lang) (ty : Lean.Expr) : MetaM Bool := do
  try discard <| reflectTp l ty; return true catch _ => return false

partial def listElems? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    return (← listElems? e.appArg!).map (e.appFn!.appArg! :: ·)
  return none

/-- The data type of an object type, if it is one. -/
partial def dataOfTp (l : Lang) (t : Lean.Expr) : MetaM Lean.Expr := do
  let t ← whnfR t
  let as := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Tp.base => return mkApp (l.dataC ``DataTp.base) as.back!
  | some ``Tp.int => return mkApp (l.dataC ``DataTp.int) as.back!
  | some ``Tp.bool => return l.dataC ``DataTp.bool
  | some ``Tp.unit => return l.dataC ``DataTp.unit
  | some ``Tp.prod =>
    return mkApp2 (l.dataC ``DataTp.prod) (← dataOfTp l as[as.size - 2]!) (← dataOfTp l as.back!)
  | some ``Tp.array => return mkApp (l.dataC ``DataTp.array) (← dataOfTp l as.back!)
  | some ``Tp.vec => return mkApp2 (l.dataC ``DataTp.vec) as[as.size - 2]! (← dataOfTp l as.back!)
  | some ``Tp.sum =>
    let some ts ← listElems? as.back! | throwError "lift: not a data type{indentExpr t}"
    let dts ← ts.mapM (dataOfTp l)
    let dtTy ← mkAppM ``Language.DataTp #[l.L]
    return mkApp (l.dataC ``DataTp.sum) (← mkListLit dtTy dts)
  | _ => throwError "lift: not a data type{indentExpr t}"

/-- A projection applied to a variable, as the projection function's
application, as the source writes it. -/
partial def projToApp (e : Lean.Expr) : MetaM Lean.Expr := do
  match e with
  | .proj S i s => mkProjection (← projToApp s) (getStructureFields (← getEnv) S)[i]!
  | _ => return e

/-- The representative a relation `x = rhs` names. For an erasure
`erase s a`, the erasure is unfolded until it is `a`, a projection of `a` (as
the source writes it), or a value no longer mentioning `a` (`()`, a field of
a constructor application); nothing beyond it is unfolded. -/
partial def repOf (rhs : Lean.Expr) : MetaM Lean.Expr := do
  let isProjApp ← match rhs.getAppFn.constName? with
    | some f => pure (← getProjectionFnInfo? f).isSome
    | none => pure false
  unless rhs.isAppOf ``Lift.erase || isProjApp do return rhs
  let a := rhs.appArg!
  -- Bound variables stay: they are the AST's atoms.
  let whnfCore (e : Lean.Expr) := withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)
  let rec go (e : Lean.Expr) (fuel : Nat) : MetaM Lean.Expr := do
    let e := e.headBeta
    if e == a || !(e.find? (· == a)).isSome then return e
    if let .proj _ _ s := e then
      if s == a then return ← projToApp e
    if let some f := e.getAppFn.constName? then
      if let some info ← getProjectionFnInfo? f then
        if e.getAppNumArgs == info.numParams + 1 && e.appArg! == a then
          -- A projection of a constructor application reduces; of a variable,
          -- it is the representative.
          let S := (← getConstInfoCtor info.ctorName).induct
          let e' ← whnfCore (.proj S info.i a)
          unless e'.isProj do return ← go e' (fuel - 1)
          return e
    if fuel == 0 then return e
    let e' ← whnfCore e
    if e' != e then return ← go e' (fuel - 1)
    -- A field of the erasure, which is a definition.
    if let .proj .. := e.getAppFn then
      if let some f ← reduceProj? e.getAppFn then return ← go (mkAppN f e.getAppArgs) (fuel - 1)
    match ← unfoldDefinition? e with
    | some e' => go e' (fuel - 1)
    | none => return e
  go rhs 64

/-- `Lift.Rep ℓ t σ`. -/
def Lang.rep (l : Lang) (t σ : Lean.Expr) : MetaM Lean.Expr :=
  mkAppOptM ``Lift.Rep #[none, none, l.lift, t, σ]

def reflectRep? (l : Lang) (σ : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let t ← if ← isObjType l σ then reflectData l σ
    else mkFreshExprMVar (← mkAppM ``Language.DataTp #[l.L])
  let repTy ← whnf (← l.rep t σ)
  let mut found := #[]
  if let some I := repTy.getAppFn.constName? then
    if let .inductInfo ii ← getConstInfo I then
      for ctor in ii.ctors do
        let saved ← saveState
        let c ← mkConstWithFreshMVarLevels ctor
        let (args, _, cty) ← forallMetaTelescopeReducing (← inferType c)
        if ← isDefEq cty repTy then
          let s ← instantiateMVars (mkAppN c args)
          unless s.hasExprMVar do found := found.push s
        saved.restore
  match found with
  | #[s] => return some s
  | #[] => return none
  | _ => throwError "lift: several representations of the source type{indentExpr σ}\n\
      {found.toList.map indentExpr}"

/-- The representation of the source type `σ` in the lift: the one
constructor of the lift's representation type that represents `σ`. For an
object type, its AST type is the type's own, found first: unification
cannot solve `M.V ?t = σ` for `?t`. -/
def reflectRep (l : Lang) (σ : Lean.Expr) : MetaM Lean.Expr := do
  if let some s ← reflectRep? l σ then return s
  if (σ.find? (·.isConstOf ``UInt32)).isSome then
    throwError "lift: `UInt32` is not supported yet; use `BitVec 32`{indentExpr σ}"
  throwError "lift: no representation of the source type{indentExpr σ}"

/-- The AST type a representation is indexed by. -/
def repData (l : Lang) (s : Lean.Expr) : MetaM Lean.Expr := do
  let t ← mkFreshExprMVar (← mkAppM ``Language.DataTp #[l.L])
  let σ ← mkFreshExprMVar (mkSort Level.one)
  unless ← isDefEq (← inferType s) (← l.rep t σ) do
    throwError "lift: internal error, not a representation{indentExpr s}"
  instantiateMVars t

def mkNatLtProof (i k : Nat) : Lean.Expr :=
  match i, k with
  | 0, k + 1 => mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit k)
  | i + 1, k + 1 => mkApp3 (mkConst ``Nat.succ_lt_succ) (mkNatLit i) (mkNatLit k) (mkNatLtProof i k)
  | _, _ => unreachable!

def excludedSumInductives : Array Name :=
  #[``BitVec, ``UInt32, ``Bool, ``PUnit, ``Prod, ``Array, ``Vector]

structure FieldShape where
  name : Name
  isProp : Bool
  ty : Lean.Expr
  tp : Lean.Expr
  erase : Lean.Expr
  isObj : Bool
  deriving Inhabited

structure CtorShape where
  name : Name
  index : Nat
  fields : Array FieldShape
  payloadTp : Lean.Expr
  deriving Inhabited

structure SumShape where
  indName : Name
  levels : List Level
  params : Array Lean.Expr
  ty : Lean.Expr
  ctors : Array CtorShape
  compTps : List Lean.Expr
  tsExpr : Lean.Expr
  sumTp : Lean.Expr
  erase : Lean.Expr
  deriving Inhabited

def packProdTp (l : Lang) : List Lean.Expr → Lean.Expr
  | [] => l.tpC ``Tp.unit
  | [t] => t
  | t :: ts => mkApp2 (l.tpC ``Tp.prod) t (packProdTp l ts)

def packProdVal (l : Lang) : List (Lean.Expr × Lean.Expr) → Lean.Expr × Lean.Expr
  | [] => (mkConst ``Unit.unit, l.tpC ``Tp.unit)
  | [(v, t)] => (v, t)
  | (v, t) :: rest =>
    let (rv, rt) := packProdVal l rest
    (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (l.val t) (l.val rt) v rv,
      mkApp2 (l.tpC ``Tp.prod) t rt)

mutual

partial def fieldRep? (l : Lang) (d : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Bool)) := do
  if ← isObjType l d then
    let tp ← reflectTp l d
    let er ← withLocalDeclD `x d fun x => mkLambdaFVars #[x] x
    return some (tp, er, true)
  if let some s ← reflectRep? l d then
    let dt ← repData l s
    let tp ← whnf (← mkAppM ``Subtype.val #[dt])
    let er ← withLocalDeclD `x d fun x => do
      mkLambdaFVars #[x] (← repOf (← mkAppOptM ``Lift.erase #[none, none, l.lift, none, none, s, x]))
    return some (tp, er, false)
  if let some ss ← sumShape? l d then
    return some (ss.sumTp, ss.erase, false)
  return none

partial def sumShape? (l : Lang) (σ : Lean.Expr) : MetaM (Option SumShape) := do
  let ty ← whnf σ
  let some I := ty.getAppFn.constName? | return none
  if excludedSumInductives.contains I then return none
  let env ← getEnv
  if isStructure env I || isClass env I then return none
  let some (.inductInfo ii) := env.find? I | return none
  if ii.isRec || ii.isNested || ii.all.length != 1 || ii.numIndices != 0 then return none
  let params := ty.getAppArgs
  if params.size != ii.numParams then return none
  if ← isProp ty then return none
  unless ← isDefEq (← inferType ty) (mkSort Level.one) do return none
  let us := ty.getAppFn.constLevels!
  let mut ctors : Array CtorShape := #[]
  for (c, idx) in ii.ctors.zipIdx do
    let cInfo ← getConstInfoCtor c
    let mut cTy := cInfo.type.instantiateLevelParams cInfo.levelParams us
    let mut okParams := true
    for p in params do
      match ← whnf cTy with
      | .forallE _ _ b _ => cTy := b.instantiate1 p
      | _ => okParams := false; break
    unless okParams do return none
    let rec collectFields (k : Nat) (fTy : Lean.Expr) (prev : Array Lean.Expr)
        (acc : Array FieldShape) : MetaM (Option (Array FieldShape)) := do
      if k == 0 then return some acc
      let .forallE n d b _ ← whnf fTy | return none
      if ← isProp d then
        let fs : FieldShape :=
          { name := n, isProp := true, ty := d, tp := l.tpC ``Tp.unit
            erase := mkConst ``Unit.unit, isObj := false }
        withLocalDeclD n d fun x =>
          collectFields (k - 1) (b.instantiate1 x) (prev.push x) (acc.push fs)
      else
        if prev.any (fun p => d.containsFVar p.fvarId!) then return none
        if (d.find? (·.isConstOf I)).isSome then return none
        let some (tp, er, obj) ← fieldRep? l d | return none
        let fs : FieldShape :=
          { name := n, isProp := false, ty := d, tp, erase := er, isObj := obj }
        withLocalDeclD n d fun x =>
          collectFields (k - 1) (b.instantiate1 x) (prev.push x) (acc.push fs)
    let some fields ← collectFields cInfo.numFields cTy #[] #[] | return none
    let rtTps := (fields.filter (!·.isProp)).toList.map (·.tp)
    let payloadTp := packProdTp l rtTps
    ctors := ctors.push { name := c, index := idx, fields, payloadTp }
  let compTps := ctors.toList.map (·.payloadTp)
  let tsExpr ← mkListLit l.tp compTps
  let sumTp := mkApp (l.tpC ``Tp.sum) tsExpr
  let casesName := mkCasesOnName I
  let casesInfo ← getConstInfo casesName
  let casesLevels :=
    if casesInfo.levelParams.length == ii.levelParams.length + 1 then Level.one :: us else us
  let motive ← withLocalDeclD `x ty fun x => mkLambdaFVars #[x] (l.val sumTp)
  let tsLen := mkApp2 (mkConst ``List.length [Level.zero]) l.tp tsExpr
  let finTy := mkApp (mkConst ``Fin) tsLen
  let denoteAt := mkApp3 (mkConst ``Tp.denoteAt) l.base
    (mkApp2 (mkConst ``Language.Model.denote) l.L l.model) tsExpr
  let mut alts : Array Lean.Expr := #[]
  for cs in ctors do
    let cInfo ← getConstInfoCtor cs.name
    let mut cTy := cInfo.type.instantiateLevelParams cInfo.levelParams us
    for p in params do
      let .forallE _ _ b _ ← whnf cTy | return none
      cTy := b.instantiate1 p
    let rec buildAlt (k : Nat) (fTy : Lean.Expr) (fIdx : Nat) (xs : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if k == 0 then
        let mut rtVals : List (Lean.Expr × Lean.Expr) := []
        for (x, f) in xs.zip cs.fields do
          if !f.isProp then
            let v := if f.isObj then x else mkApp f.erase x
            rtVals := rtVals ++ [(v, f.tp)]
        let (payload, _) := packProdVal l rtVals
        let finI := mkApp3 (mkConst ``Fin.mk) tsLen (mkNatLit cs.index)
          (mkNatLtProof cs.index ctors.size)
        let sig := mkApp4 (mkConst ``Sigma.mk [Level.zero, Level.zero]) finTy denoteAt finI payload
        mkLambdaFVars xs sig
      else
        let .forallE n d b _ ← whnf fTy | throwError "lift: internal error building sum eraser"
        withLocalDeclD n d fun x => buildAlt (k - 1) (b.instantiate1 x) (fIdx + 1) (xs.push x)
    alts := alts.push (← buildAlt cInfo.numFields cTy 0 #[])
  let erase ← withLocalDeclD `x ty fun x =>
    mkLambdaFVars #[x] (mkAppN (mkConst casesName casesLevels) (params ++ #[motive, x] ++ alts))
  return some { indName := I, levels := us, params, ty, ctors, compTps, tsExpr, sumTp, erase }

end

/-- How source values of type `σ` are represented: an object type `t` and a
relation `M.V t → σ → Prop`. Equality for object types; otherwise the graph
of the erasure. -/
def relFor (l : Lang) (σ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  if ← isObjType l σ then
    let t ← reflectTp l σ
    return (t, ← mkAppOptM ``Eq #[l.val t])
  if let some s ← reflectRep? l σ then
    let t ← whnf (← mkAppM ``Subtype.val #[← repData l s])
    let R ← withLocalDeclD `v (l.val t) fun v => withLocalDeclD `a σ fun a => do
      mkLambdaFVars #[v, a] (← mkEq v (← mkAppOptM ``Lift.erase #[none, none, l.lift, none, none, s, a]))
    return (t, R)
  if let some ss ← sumShape? l σ then
    let R ← withLocalDeclD `v (l.val ss.sumTp) fun v => withLocalDeclD `a σ fun a => do
      mkLambdaFVars #[v, a] (← mkEq v (mkApp ss.erase a))
    return (ss.sumTp, R)
  if (σ.find? (·.isConstOf ``UInt32)).isSome then
    throwError "lift: `UInt32` is not supported yet; use `BitVec 32`{indentExpr σ}"
  throwError "lift: no representation of the source type{indentExpr σ}"

/-- `relFor` for a result type `σ y` that may depend on a source argument
`y : τ`: the object type, which may not, and the relation as a function of
`y`. -/
def relForDep (l : Lang) (τ σ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let n := if let .lam n .. := σ then n else `y
  withLocalDeclD n τ fun y => do
    let (t, R) ← relFor l (σ.beta #[y])
    let t ← instantiateMVars t
    if t.containsFVar y.fvarId! then
      throwError "lift: the AST type of{indentExpr (σ.beta #[y])}
depends on the argument"
    return (t, ← mkLambdaFVars #[y] (← instantiateMVars R))

/-- The representation of a result type `σ y` that may depend on a source
argument `y : τ`: its data type, which may not, the representation as a
function of `y` (if represented in the lift's `Rep`), and the eraser, unfolded. -/
def eraserForDep (l : Lang) (τ σ : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr × Lean.Expr) := do
  let n := if let .lam n .. := σ then n else `y
  withLocalDeclD n τ fun y => do
    let σy := σ.beta #[y]
    if let some s ← reflectRep? l σy then
      let t ← repData l s
      if t.containsFVar y.fvarId! then
        throwError "lift: the AST type of{indentExpr σy}
depends on the argument"
      let eo ← withLocalDeclD `b σy fun b => do
        mkLambdaFVars #[y, b] (← repOf (← mkAppOptM ``Lift.erase #[none, none, l.lift, none, none, s, b]))
      return (t, some (← mkLambdaFVars #[y] s), eo)
    if let some ss ← sumShape? l σy then
      let t ← dataOfTp l ss.sumTp
      if t.containsFVar y.fvarId! then
        throwError "lift: the AST type of{indentExpr σy}
depends on the argument"
      let eo ← withLocalDeclD `b σy fun b => do
        mkLambdaFVars #[y, b] (mkApp ss.erase b)
      return (t, none, eo)
    if (σy.find? (·.isConstOf ``UInt32)).isSome then
      throwError "lift: `UInt32` is not supported yet; use `BitVec 32`{indentExpr σy}"
    throwError "lift: no representation of the source type{indentExpr σy}"

/-- Split `Free E γ α`, unfolding abbreviations. -/
partial def asFree (ty : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ty ← whnfCore ty
  if ty.isAppOfArity ``Free 5 then
    let as := ty.getAppArgs
    return (as[1]!, as[3]!, as[4]!)
  match ← unfoldDefinition? ty with
  | some ty => asFree ty
  | none => throwError "lift: expected a `Free` computation, got{indentExpr ty}"

/-- The monad `Free E γ` of a computation type. -/
partial def freeMonad (ty : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnfCore ty
  if ty.isAppOfArity ``Free 5 then return ty.appFn!
  match ← unfoldDefinition? ty with
  | some ty => freeMonad ty
  | none => throwError "lift: expected a `Free` computation, got{indentExpr ty}"

def isFree (ty : Lean.Expr) : MetaM Bool := do
  try discard <| asFree ty; return true catch _ => return false

def isEmptyType (ty : Lean.Expr) : MetaM Bool := do
  let ty ← whnf ty
  return ty.isConstOf ``Empty || ty.isConstOf ``PEmpty

/-- `fun b => nomatch b` over an empty type `bt`, into `C b`. -/
def absurdLam (n : Name) (bt : Lean.Expr) (C : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr :=
  withLocalDeclD n bt fun b => do
    let elim := if (← whnf bt).isConstOf ``Empty then ``Empty.elim else ``PEmpty.elim
    mkLambdaFVars #[b] (← mkAppOptM elim #[← C b, b])

/-! ## The rule table -/

/-- The shape of a registered rule's source: a value bound for the rest
(`tk v`), an operation followed by code (`src >>= tk`), or one in tail
position. -/
inductive RuleKind
| value
| bind
| tail
deriving BEq, Inhabited

/-- A table entry: how a source construct maps to a certificate rule. -/
structure Entry where
  /-- A closed lambda over the pattern variables. Its body is matched against
  the source; its head symbol is the entry's key. -/
  pattern : Lean.Expr
  /-- Values (literals, builtins) are bound to a variable for the rest of the
  computation; computations are followed by a continuation, or are in tail
  position. -/
  isValue : Bool
  rule : Name
  tailRule : Option Name := none
  /-- Rule arguments as functions of the pattern variables, where a variable
  ranging over `Type` is passed as the corresponding object type. -/
  args : List (Name × Lean.Expr)
  tailArgs : List (Name × Lean.Expr) := args
  /-- Shown when the head symbol matches but the pattern does not. -/
  hint : Option String := none
  /-- For a registered rule: the shape of its source. Its pattern is its
  conclusion, so `pattern` and `args` are unused. -/
  kind : Option RuleKind := none

def Entry.head (e : Entry) : MetaM Name := do
  lambdaTelescope e.pattern fun _ body => do
    let some n := body.getAppFn.constName? | throwError "lift: entry pattern without a head"
    return n

/-- The variables of an entry's argument functions: those ranging over `Type`
become object types, and types mentioning them become denotations. -/
def withArgVars (l : Lang) (xs : Array Lean.Expr)
    (k : Array Lean.Expr → Array Lean.Expr → MetaM α) : MetaM α := do
  let rec go (i : Nat) (ys subst : Array Lean.Expr) : MetaM α := do
    if h : i < xs.size then
      let x := xs[i]
      let ty ← inferType x
      let n ← x.fvarId!.getUserName
      if ty.isType then
        withLocalDeclD n l.tp fun s =>
          go (i + 1) (ys.push s) (subst.push (l.val s))
      else
        withLocalDeclD n (ty.replaceFVars (xs.extract 0 i) subst) fun y =>
          go (i + 1) (ys.push y) (subst.push y)
    else k ys subst
  go 0 #[] #[]

/-- An argument function over the pattern variables `xs`, given its body in
terms of the new variables and the substitution for the old ones. -/
def argFn (l : Lang) (xs : Array Lean.Expr)
    (f : Array Lean.Expr → Array Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
  withArgVars l xs fun ys subst => do mkLambdaFVars ys (← f ys subst)

/-- A builtin: a source pattern, and the builtin as a function of the
pattern's static variables: its type variables (as object types), natural
numbers (lengths, indices, widths), operation names, and proofs about
these alone. Its operands are the pattern's other variables that are not
proofs, in order. -/
def builtinEntry (l : Lang) (pat b : Lean.Expr) : MetaM Entry := do
  lambdaTelescope pat fun xs body => do
    let mut isStatic : Array Bool := #[]
    -- Proofs (bounds) are not operands.
    let isProof ← xs.mapM fun x => do isProp (← inferType x)
    for x in xs, p in isProof do
      let ty ← inferType x
      let static ← if ty.isType || ty.isConstOf ``Nat || ty.isConstOf ``IntSemantics.IntOp ||
          ty.isConstOf ``IntSemantics.CmpOp then pure true
        else if p then
          -- A proof about static variables only (`i < n`).
          pure <| (xs.zip isStatic).all fun (y, st) => st || !ty.containsFVar y.fvarId!
        else pure false
      isStatic := isStatic.push static
    let static := isStatic
    let builtin (ys : Array Lean.Expr) : Lean.Expr :=
      (mkAppN b ((ys.zip static).filterMap fun (y, t) => if t then some y else none)).headBeta
    let bArg ← argFn l xs fun ys _ => return builtin ys
    let argsArg ← argFn l xs fun ys _ => do
      let bb := builtin ys
      let .app (.app _ inp) _ ← whnf (← inferType bb) |
        throwError "lift: not a builtin{indentExpr bb}"
      let some tps ← listElems? inp | throwError "lift: builtin inputs{indentExpr inp}"
      let vs := ((ys.zip static).zip isProof).filterMap fun ((y, t), p) =>
        if t || p then none else some y
      let tpT := l.tp
      let V := mkApp2 (mkConst ``Language.Model.V) l.L l.model
      let mut h ← mkAppOptM ``HList.nil #[tpT, V]
      let mut rest ← mkAppOptM ``List.nil #[tpT]
      for (tp, v) in (tps.zip vs.toList).reverse do
        h ← mkAppOptM ``HList.cons #[tpT, V, tp, rest, v, h]
        rest ← mkAppOptM ``List.cons #[tpT, tp, rest]
      return h
    let rArg ← argFn l xs fun _ subst => return body.replaceFVars xs subst
    return { pattern := pat, isValue := true, rule := ``ExprCert.builtin
             args := [(`b, bArg), (`args, argsArg), (`r, rArg)] }

/-- A literal of a data type, given as a function of the pattern variables
(a width). -/
def literalEntry (pat tp : Lean.Expr) : MetaM Entry := do
  lambdaTelescope pat fun xs body => do
    return { pattern := pat, isValue := true, rule := ``ExprCert.lit
             args := [(`tp, ← mkLambdaFVars xs (tp.beta xs)), (`v, ← mkLambdaFVars xs body)] }

/-- A table entry's term, elaborated. -/
def elabEntryTerm (stx : Term) : Term.TermElabM Lean.Expr := do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "lift: ill-formed table entry{indentExpr e}"
  return e

/-- A literal entry: a pattern, and its type as a function of the language. -/
def litEntry (l : Lang) (p a : Term) : Term.TermElabM Entry := do
  literalEntry (← elabEntryTerm p) ((← elabEntryTerm a).beta #[l.L])

/-- A builtin entry: a pattern, and its builtin as a function of the language. -/
def biEntry (l : Lang) (p b : Term) : Term.TermElabM Entry := do
  builtinEntry l (← elabEntryTerm p) ((← elabEntryTerm b).beta #[l.L])

/-- Literals. -/
def litsEntries (l : Lang) : Term.TermElabM (Array Entry) := do
  return #[
    ← litEntry l (← `(fun (n k : Nat) => (OfNat.ofNat k : BitVec n)))
      (← `(fun (L : Language) (n _k : Nat) => (DataTp.int n : L.DataTp))),
    ← litEntry l (← `(true)) (← `(fun (L : Language) => (DataTp.bool : L.DataTp))),
    ← litEntry l (← `(false)) (← `(fun (L : Language) => (DataTp.bool : L.DataTp))),
    ← litEntry l (← `(())) (← `(fun (L : Language) => (DataTp.unit : L.DataTp))),
    ← litEntry l (← `(PUnit.unit.{1})) (← `(fun (L : Language) => (DataTp.unit : L.DataTp)))]

/-- Lean's `BitVec` operations. -/
def bvsEntries (l : Lang) : Term.TermElabM (Array Entry) := do
  return #[
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a + b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .add n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a - b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .sub n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a * b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .mul n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a / b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .udiv n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a % b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .umod n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.sdiv b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .sdiv n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.srem b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .srem n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.smod b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .smod n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.sshiftRight' b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .sshr n)),
    ← biEntry l (← `(fun (n : Nat) (a : BitVec n) => -a))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bneg L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a <<< b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .shl n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a >>> b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bv L .ushr n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => decide (a ≤ b)))
      (← `(fun (L : Language) (n : Nat) => @Builtin.ule L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.sle b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.sle L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a &&& b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.arith L .and n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a ||| b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.arith L .or n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a ^^^ b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.arith L .xor n)),
    ← biEntry l (← `(fun (n : Nat) (a : BitVec n) => ~~~a))
      (← `(fun (L : Language) (n : Nat) => @Builtin.bnot L n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a == b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .eq n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => decide (a = b)))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .eq n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => decide (a < b)))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .uLt n)),
    ← biEntry l (← `(fun (n : Nat) (a b : BitVec n) => a.slt b))
      (← `(fun (L : Language) (n : Nat) => @Builtin.cmp L .sLt n)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => a.setWidth m))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.cast L n m)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => a.signExtend m))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.sext L n m))]

/-- Checked operations, as the source writes them (`Freigen.IntSemantics`). -/
def checkedEntries (l : Lang) : Term.TermElabM (Array Entry) := do
  return #[
    ← biEntry l (← `(fun (n : Nat) (op : IntSemantics.IntOp) (a b : BitVec n)
          (h : (IntSemantics.eval op a b).isOk) => IntSemantics.checked op a b h))
      (← `(fun (L : Language) (n : Nat) (op : IntSemantics.IntOp) => @Builtin.arith L op n)),
    ← biEntry l (← `(fun (n : Nat) (op : IntSemantics.CmpOp) (a b : BitVec n) => IntSemantics.cmp op a b))
      (← `(fun (L : Language) (n : Nat) (op : IntSemantics.CmpOp) => @Builtin.cmp L op n)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => IntSemantics.cast m a))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.cast L n m)),
    ← biEntry l (← `(fun (n m : Nat) (a : BitVec n) => IntSemantics.sext m a))
      (← `(fun (L : Language) (n m : Nat) => @Builtin.sext L n m))]

/-- Booleans, pairs, arrays and vectors. -/
def dataEntries (l : Lang) : Term.TermElabM (Array Entry) := do
  return #[
    ← biEntry l (← `(fun (a : Bool) => !a)) (← `(fun (L : Language) => @Builtin.not L)),
    ← biEntry l (← `(fun (a b : Bool) => a && b)) (← `(fun (L : Language) => @Builtin.and L)),
    ← biEntry l (← `(fun (a b : Bool) => a || b)) (← `(fun (L : Language) => @Builtin.or L)),
    ← biEntry l (← `(fun (a b : Bool) => a == b)) (← `(fun (L : Language) => @Builtin.bEq L)),
    ← biEntry l (← `(fun {α β : Type} (a : α) (b : β) => (a, b)))
      (← `(fun (L : Language) (a b : L.Tp) => @Builtin.pair L a b)),
    ← biEntry l (← `(fun {α β : Type} (p : α × β) => p.1)) (← `(fun (L : Language) (a b : L.Tp) => @Builtin.fst L a b)),
    ← biEntry l (← `(fun {α β : Type} (p : α × β) => p.2)) (← `(fun (L : Language) (a b : L.Tp) => @Builtin.snd L a b)),
    ← biEntry l (← `(fun {α : Type} => (#[] : Array α))) (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrEmpty L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) (x : α) => xs.push x))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrPush L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) => BitVec.ofNat 32 xs.size))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrLen L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) (i : BitVec 32) (h : i.toNat < xs.size) => xs[i.toNat]'h))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrGet L a)),
    ← biEntry l (← `(fun {α : Type} (xs : Array α) (i : BitVec 32) (x : α) (h : i.toNat < xs.size) =>
        xs.set i.toNat x h))
      (← `(fun (L : Language) (a : L.Tp) => @Builtin.arrSet L a)),
    ← biEntry l (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : BitVec 32) (h : i.toNat < n) =>
        v[i.toNat]'h))
      (← `(fun (L : Language) (a : L.Tp) (n : Nat) => @Builtin.vecGet L a n)),
    ← biEntry l (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : BitVec 32) (x : α)
        (h : i.toNat < n) => v.set i.toNat x h))
      (← `(fun (L : Language) (a : L.Tp) (n : Nat) => @Builtin.vecSet L a n))]

/-- Vector accesses and updates at a natural number (`v[0]`, `v.set 0 x`): the
index as an `int 32` literal, then `vecGet` or `vecSet` (`ExprCert.vecGetNat`,
`ExprCert.vecSetNat`). -/
def vecNatEntries (l : Lang) : Term.TermElabM (Array Entry) := do
  let get ← elabEntryTerm (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (h : i < n) =>
    v[i]'h))
  let set ← elabEntryTerm (← `(fun {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (x : α)
    (h : i < n) => v.set i x h))
  let getE ← lambdaTelescope get fun xs _ => do
    let arg (j : Nat) := argFn l xs fun ys _ => return ys[j]!
    return { pattern := get, isValue := true, rule := ``ExprCert.vecGetNat
             args := [(`a, ← arg 0), (`n, ← arg 1), (`v, ← arg 2), (`i, ← arg 3),
               (`hi, ← arg 4)] : Entry }
  let setE ← lambdaTelescope set fun xs _ => do
    let arg (j : Nat) := argFn l xs fun ys _ => return ys[j]!
    return { pattern := set, isValue := true, rule := ``ExprCert.vecSetNat
             args := [(`a, ← arg 0), (`n, ← arg 1), (`v, ← arg 2), (`i, ← arg 3),
               (`x, ← arg 4), (`hi, ← arg 5)] : Entry }
  return #[getE, setE]

/-- The built-in entries for literals and builtins. Builtins and literal types
are written as functions of the language. -/
def staticEntries (l : Lang) : Term.TermElabM (Array Entry) :=
  return (← litsEntries l) ++ (← bvsEntries l) ++ (← checkedEntries l) ++ (← dataEntries l) ++
    (← vecNatEntries l)

/-- The elements of a vector literal `#v[x₁, …, xₖ]`, if `v` is one. -/
def vecLitElems? (v : Lean.Expr) : Option (Array Lean.Expr) := do
  guard (v.isAppOfArity ``Vector.mk 4)
  let arr := v.getArg! 2
  guard (arr.isAppOfArity ``List.toArray 2)
  let (_, xs) ← arr.appArg!.listLit?
  return xs.toArray

/-- Vector literals of length `k`: `fun {α} (x₁ … xₖ : α) => #v[x₁, …, xₖ]`, by
`vecLit k`. -/
def vecLitEntry (l : Lang) (k : Nat) : MetaM Entry := do
  let b ← withLocalDeclD `L (mkConst ``Language) fun L =>
    withLocalDeclD `a (mkApp (mkConst ``Language.Tp) L) fun a =>
      mkLambdaFVars #[L, a] (mkApp3 (mkConst ``Builtin.vecLit) L a (mkNatLit k))
  let pat ← withLocalDecl `α .implicit (mkSort Level.one) fun α => do
    let rec go (i : Nat) (xs : Array Lean.Expr) : MetaM Lean.Expr := do
      if i < k then
        withLocalDeclD (.mkSimple s!"x{i}") α fun x => go (i + 1) (xs.push x)
      else
        let arr ← mkAppM ``List.toArray #[← mkListLit α xs.toList]
        let size ← mkEqRefl (← mkAppM ``Array.size #[arr])
        let v := mkApp4 (mkConst ``Vector.mk [Level.zero]) α (mkNatLit k) arr size
        mkLambdaFVars (#[α] ++ xs) v
    go 0 #[]
  builtinEntry l pat (b.beta #[l.L])

/-- Raw operations of the language, for the identity lift. -/
def opEntry (l : Lang) : MetaM Entry := do
  let L := l.L
  let tagIn (γ : Lean.Expr) := mkAppM ``Language.Op #[L, γ]
  let inpOf (γ e : Lean.Expr) : MetaM Lean.Expr := do
    return l.val (← mkAppM ``Subtype.val #[← mkAppM ``Language.input #[L, γ, e]])
  withLocalDecl `γ .implicit (← mkAppM ``Language.Ctx #[L]) fun γ => do
  withLocalDeclD `e (← tagIn γ) fun e => do
  withLocalDeclD `inp (← inpOf γ e) fun inp => do
  let fam ← withLocalDeclD `e (← tagIn γ) fun e' => do mkLambdaFVars #[e'] (← inpOf γ e')
  let sig ← mkAppOptM ``Sigma.mk #[← tagIn γ, fam, e, inp]
  let opFn ← mkAppOptM ``Free.op #[none, mkApp2 (mkConst ``Language.denote) L l.model, none, γ, sig]
  let .forallE _ sbTy _ _ ← whnfR (← inferType opFn) | throwError "lift: unexpected operation type"
  withLocalDeclD `sb sbTy fun sb => do
  let xs := #[γ, e, inp, sb]
  let arg (i : Nat) := argFn l xs fun ys _ => return ys[i]!
  return { pattern := ← mkLambdaFVars xs (mkApp opFn sb), isValue := false
           rule := ``ExprCert.op_eq, tailRule := ``ExprCert.op_eq_tail
           args := [(`e, ← arg 1), (`inp, ← arg 2), (`sb, ← arg 3)] }

/-- Branches on a boolean, with sources over `F`. -/
def iteEntry (l : Lang) (Γ' F : Lean.Expr) : MetaM Entry := do
  withLocalDecl `γ' .implicit Γ' fun γ => do
  withLocalDecl `σ .implicit (mkSort Level.one) fun σ => do
  withLocalDeclD `c (mkConst ``Bool) fun c => do
  let fr ← mkAppOptM ``Free #[none, F, none, γ, σ]
  withLocalDeclD `t fr fun t => do
  withLocalDeclD `e fr fun e => do
  let xs := #[γ, σ, c, t, e]
  let body ← mkAppOptM ``ite #[fr, ← mkEq c (mkConst ``Bool.true), none, t, e]
  let arg (i : Nat) := argFn l xs fun ys _ => return ys[i]!
  let common := [(`c, ← arg 2), (`st, ← arg 3), (`se, ← arg 4)]
  return { pattern := ← mkLambdaFVars xs body, isValue := false
           rule := ``ExprCert.ite, tailRule := ``ExprCert.ite_tail
           args := common, tailArgs := common
           hint := "conditions must be booleans: write `decide (x < y)` rather than `x < y`" }

/-- A registered rule, keyed by the head symbol of its source. -/
def ruleEntry (c : Name) : MetaM (Name × Entry) := do
  let r ← RuleInst.new c
  unless r.concl.isAppOfArity ``ExprCert 14 do
    throwError "lift: `{c}` is not an expression certificate rule"
  let src ← instantiateMVars r.concl.appArg!
  let (kind, v) :=
    if src.getAppFn.isMVar then (RuleKind.value, src.appArg!)
    else if src.isAppOfArity ``Bind.bind 6 then (.bind, src.getArg! 4)
    else (.tail, src)
  let some head := v.getAppFn.constName? |
    throwError "lift: the source of rule `{c}` has no head symbol{indentExpr v}"
  return (head, { pattern := mkConst c, isValue := kind == .value, rule := c, args := []
                  kind := some kind })

/-- Calls to a function in scope: a helper definition or a join point. -/
def callEntry (l : Lang) (key inp out αo Ro : Lean.Expr) : MetaM Entry := do
  let .forallE n τ _ _ ← whnfR (← inferType key) | throwError "lift: not a function{indentExpr key}"
  withLocalDeclD n τ fun x => do
    let xs := #[x]
    let const (v : Lean.Expr) := argFn l xs fun _ _ => return v
    -- The AST argument `x` is left to the relation premise.
    -- The result type and relation may depend on the argument; they are taken
    -- from the function certificate, not inferred.
    let common := [(`inp, ← const inp), (`src, ← const key), (`αo, ← const αo), (`Ro, ← const Ro),
      (`y, ← argFn l xs fun ys _ => return ys[0]!)]
    return { pattern := ← mkLambdaFVars xs (mkApp key x), isValue := false
             rule := ``ExprCert.app, tailRule := ``ExprCert.app_tail
             args := (`out, ← const out) :: common, tailArgs := common }

/-- Calls to a pure definition `key` of one argument, or uses of a constant `key`: values,
certified at the definition's value (`ExprCert.appPure`, `ExprCert.appConst`). -/
def pureEntry (l : Lang) (key inp out : Lean.Expr) (isConst : Bool) : MetaM Entry := do
  if isConst then
    let g ← withLocalDeclD `u (mkConst ``Unit) fun u => mkLambdaFVars #[u] key
    return { pattern := key, isValue := true, rule := ``ExprCert.appConst
             args := [(`out, out), (`g, g)] }
  let .forallE n τ _ _ ← whnfR (← inferType key) | throwError "lift: not a function{indentExpr key}"
  withLocalDeclD n τ fun x => do
    let xs := #[x]
    let const (v : Lean.Expr) := argFn l xs fun _ _ => return v
    return { pattern := ← mkLambdaFVars xs (mkApp key x), isValue := true
             rule := ``ExprCert.appPure
             args := [(`inp, ← const inp), (`out, ← const out), (`g, ← const key),
               (`y, ← argFn l xs fun ys _ => return ys[0]!)] }


/-! ## Traversal state -/

/-- A function in scope, with its certificate at the current heap. -/
structure FnInfo where
  src : Lean.Expr
  cert : Lean.Expr
  /-- For a pure definition: the definition at its parameters, and whether it is a
  constant. Its source is `fun y => pure (key y)`. -/
  pureDef : Option (Lean.Expr × Bool) := none

/-- A source variable with no AST variable of its own (a proof, a
value paired with a proof): the atom representing it, and a proof that the registered
relation holds between them. -/
structure Ghost where
  var : Lean.Expr
  rep : Lean.Expr
  proof : Lean.Expr

structure Ctx where
  lang : Lang
  /-- The source effects, over the language's contexts `Γ'`. -/
  Γ' : Lean.Expr
  F : Lean.Expr
  sim : Lean.Expr
  heap : Lean.Expr
  /-- Source variables standing for AST variables. -/
  atoms : Array Lean.Expr := #[]
  /-- Hypotheses from rule premises, about source variables. -/
  hyps : Array Lean.Expr := #[]
  ghosts : Array Ghost := #[]
  fns : Array FnInfo := #[]
  /-- Entries, by head symbol. -/
  table : Std.HashMap Name (Array Entry)
  /-- Operation wrappers, unfolded to raw operations. -/
  wrappers : Array Name
  /-- Definitions matching may unfold besides reducible ones and instances: the
  language and the lift, with their auxiliary definitions. -/
  unfoldable : Array Name
  /-- Whether the lift is the identity, over the language's own operations. -/
  identity : Bool

abbrev M := ReaderT Ctx MetaM

/-- Unification for matching the source. It may unfold the language, the lift,
reducible definitions, instances and structure projections, together with
their auxiliary definitions (such as compiled pattern matches), and type
synonyms, but never user definitions of values. -/
def matchDefEq (a b : Lean.Expr) : M Bool := do
  let allowed := (← read).unfoldable
  let ok (n : Name) : CoreM Bool := do
    let env ← getEnv
    if env.isProjectionFn n || (← getReducibilityStatus n) == .reducible then return true
    -- The listed constants, instances and type synonyms (`Circuit P`) are seen through,
    -- with what is in their namespaces: auxiliary definitions (`f.match_1`, an instance's
    -- `_aux` methods) and a DSL's operations (`Circuit.intCast`). Values are not, and
    -- neither are datatypes' namespaces: their definitions (`Array.getInternal`, `Nat.pow`)
    -- would let a failing match unfold arbitrarily far.
    let mut n := n
    while !n.isAnonymous do
      if allowed.contains n || isInstanceCore env n then return true
      if let some (.defnInfo ci) := env.find? n then
        if ci.type.getForallBody.isSort then return true
      n := n.getPrefix
    return false
  withCanUnfoldPred (fun _ ci => ok ci.name) (isDefEq a b)

def isAtom (x : Lean.Expr) : M Bool := return (← read).atoms.contains x.consumeMData

def withAtom (x : Lean.Expr) (k : M α) : M α :=
  withReader (fun c => { c with atoms := c.atoms.push x }) k

/-- Whether source values of type `ty` are AST values themselves. -/
def isObj (ty : Lean.Expr) : M Bool := do
  return isValType ty || (← isObjType (← read).lang ty)

/-- Move to a larger heap: every function certificate is moved along. -/
def withHeap (h' hle : Lean.Expr) (k : M α) : M α := do
  let fns ← (← read).fns.mapM fun i => do
    let cert ← mkRule ``FnCert.mono [(`hf, i.cert), (`h', h'), (`hle, hle)]
    return { i with cert }
  withReader (fun c => { c with heap := h', fns }) k

def entriesFor (f : Lean.Expr) : M (Array Entry) := do
  let c ← read
  let calls ← c.fns.filterMapM fun i => do
    if let some (key, isConst) := i.pureDef then
      unless key.getAppFn == f do return none
      let as := (← instantiateMVars (← inferType i.cert)).getAppArgs
      return some (← pureEntry c.lang key as[8]! as[9]! isConst)
    if i.src.getAppFn == f then
      let ty ← instantiateMVars (← inferType i.cert)
      unless ty.isAppOfArity ``FnCert 17 do return none
      let as := ty.getAppArgs
      return some (← callEntry c.lang i.src as[8]! as[9]! as[11]! as[15]!)
    else return none
  let static := match f.constName? with
    | some n => c.table.getD n #[]
    | none => #[]
  return calls ++ static

/-- Set the arguments every certificate rule shares: the context, and the
result type when the rule states it. -/
def setShared (r : RuleInst) : M Unit := do
  let c ← read
  r.set `L c.lang.L
  r.set `M c.lang.model
  -- Rules over the identity lift state no source effects of their own.
  for (n, v) in [(`Γ', c.Γ'), (`F, c.F)] do
    if r.args.any (·.1 == n) then r.set n v
  r.synthInstances
  if r.args.any (·.1 == `spec) then r.set `spec c.sim

/-- The result relation is fixed later, by `concludeIn`: its type may mention
operation results that are only known once the rule is matched. -/
def setBase (r : RuleInst) (γ o _R : Lean.Expr) : M Unit := do
  let c ← read
  setShared r
  r.set `h c.heap
  r.set `γ γ
  if r.args.any (·.1 == `γ') then r.set `γ' (γ)
  if r.args.any (·.1 == `o) then r.set `o o

/-- Fix the context, result type and result relation of a rule's conclusion. -/
def concludeIn (r : RuleInst) (γ o R : Lean.Expr) : MetaM Unit := do
  let as := r.concl.getAppArgs
  unless (← isDefEq as[6]! γ) && (← isDefEq as[8]! o) && (← isDefEq as[12]! R) do
    throwError "lift: `{r.name}` concludes in the wrong context, result type or relation"

/-- Choose the relations of a rule's intermediate results that are still
open (`Ri`, `Ro`, and `Rb` for what an operation's blocks return), from their
source types. An AST type the rule leaves open (a hint's result type) is the
source type's representation. -/
def setRels (r : RuleInst) : M Unit := do
  let l := (← read).lang
  for n in [`Ri, `Ro, `Rb] do
    let some (_, m, _) := r.args.find? (·.1 == n) | continue
    if ← m.mvarId!.isAssigned then continue
    let .forallE _ vt (.forallE _ σ _ _) _ ← whnf (← instantiateMVars (← inferType m)) | continue
    let σ ← instantiateMVars σ
    if σ.hasExprMVar then continue
    let (t, R) ← relFor l σ
    let vt ← instantiateMVars vt
    if vt.isAppOfArity ``Language.Model.V 3 then
      let a := vt.appArg!
      if a.isAppOfArity ``Subtype.val 3 && a.appArg!.isMVar then
        discard <| isDefEq a.appArg! (← dataOfTp l t)
      else if a.isMVar then
        discard <| isDefEq a t
    r.set n R

def unsupported (what : String) (e : Lean.Expr) : MetaM α :=
  throwError "lift: unsupported {what}{indentExpr e}"

/-- Report a head symbol whose entries do not match. -/
def noMatch (entries : Array Entry) (x : Lean.Expr) : MetaM Unit := do
  unless entries.isEmpty do
    let hints := entries.filterMap (·.hint)
    let hint := if hints.isEmpty then "" else s!"; {hints[0]!}"
    throwError "lift: no rule matches this form{hint}{indentExpr x}"

/-- The binder name the source gives a continuation's argument, if any. -/
def sourceBinder (body : Lean.Expr) : Option Name :=
  match body.getAppArgs.back? with
  | some (.app (.lam n ..) (.bvar 0)) => some n
  | _ => none

/-- Drop unused `let`s and `have`s at the head of a continuation's body: what
the elaborator leaves of `let _ ← x` when `x` returns a structure. -/
partial def dropDeadLets (k : Lean.Expr) : Lean.Expr :=
  match k with
  | .lam n t b bi => .lam n t (go b) bi
  | _ => k
where
  go (b : Lean.Expr) : Lean.Expr :=
    match b with
    | .letE _ _ _ body _ => if body.hasLooseBVar 0 then b else go (body.lowerLooseBVars 1 1)
    | .mdata _ e => go e
    | _ => b

/-- A premise `v = y` between an atom `v` and another variable `y`, up to
reduction. -/
def substEq (d : Lean.Expr) : M (Option (Lean.Expr × Lean.Expr)) := do
  let d ← whnfR d
  unless d.isAppOfArity ``Eq 3 do return none
  let v := d.appFn!.appArg!.consumeMData
  let y ← whnf d.appArg!
  unless v.isFVar && y.isFVar && v != y && (← isAtom v) do return none
  return some (v, y)

/-- `Eq.ndrec p h : motive y`, for `p : motive v` and `h : v = y`, assigning
the AST holes of `motive v` from `p` (which `mkAppM` would not). -/
def mkNdrec (v y motive p h : Lean.Expr) : MetaM Lean.Expr := do
  unless ← isDefEq (← inferType p) (motive.beta #[v]) do
    throwError "lift: internal error, cannot transport{indentExpr p}"
  let α ← inferType v
  let u ← getLevel α
  let w ← getLevel (motive.beta #[v])
  return mkApp6 (mkConst ``Eq.ndrec [w, u]) α v motive p y h

/-- Prove `x = erase y` (or `x = y`), relating the source term `y` to an AST
atom `x` that the proof chooses: from what is known of a ghost, a hypothesis,
or the erasure itself, when it is an atom or a unit value. If the erasure is
a source term that is not yet an atom, returns it to be bound first. -/
def represent (goal : Lean.Expr) : M (Except Lean.Expr Lean.Expr) := do
  let c ← read
  let goal := (← instantiateMVars goal).headBeta
  let rhs := goal.appArg!
  let isProjApp ← match rhs.getAppFn.constName? with
    | some f => pure (← getProjectionFnInfo? f).isSome
    | none => pure false
  let y := if rhs.isAppOf ``Lift.erase || isProjApp then rhs.appArg! else rhs
  for g in c.ghosts.reverse do
    if g.var == y then
      let saved ← (saveState : MetaM Meta.SavedState)
      if ← isDefEq goal (← inferType g.proof) then return .ok g.proof
      (saved.restore : MetaM Unit)
  for g in c.ghosts.reverse do
    if g.var.isFVar && !rhs.containsFVar g.var.fvarId! then continue
    let saved ← (saveState : MetaM Meta.SavedState)
    if ← isDefEq goal (← inferType g.proof) then return .ok g.proof
    (saved.restore : MetaM Unit)
  if y.isFVar then
    for h in c.hyps do
      let hty ← inferType h
      if hty.containsFVar y.fvarId! then
        let saved ← (saveState : MetaM Meta.SavedState)
        if ← isDefEq hty goal then return .ok h
        (saved.restore : MetaM Unit)
  let goal ← whnfR goal
  if goal.isAppOfArity ``Eq 3 then
    let xm := goal.appFn!.appArg!
    for h in c.hyps.reverse do
      let hty ← whnfR (← inferType h)
      if hty.isAppOfArity ``Eq 3 then
        let hlhs := hty.appFn!.appArg!
        if (← isAtom hlhs) || !hlhs.hasFVar then
          let saved ← (saveState : MetaM Meta.SavedState)
          if ← isDefEq hty goal then return .ok h
          (saved.restore : MetaM Unit)
    let r ← repOf goal.appArg!
    if ← isAtom r then
      if ← isDefEq xm r then return .ok (← mkEqRefl r)
    else if !r.hasFVar then
      for a in c.atoms.reverse do
        let saved ← (saveState : MetaM Meta.SavedState)
        if (← isDefEq a r) && (← isDefEq xm a) then return .ok (← mkEqRefl a)
        (saved.restore : MetaM Unit)
    else if !(← (c.ghosts.map (·.var)).anyM fun g => return g.isFVar && r.containsFVar g.fvarId!) then
      return .error r
  throwError "lift: cannot represent the source term as required by{indentExpr goal}"

/-! ## Builtins -/

/-- Prove that a builtin succeeds: by computation, unfolding the values of
bound variables, or from the source's proof (an array access's bounds, or that
a checked operation answers). -/
def builtinSucceeds (ty : Lean.Expr) : MetaM Lean.Expr := do
  if ← withConfig (fun c => { c with zetaDelta := true }) (isDefEq ty.appFn!.appArg! ty.appArg!) then
    return ← mkEqRefl ty.appArg!
  for n in [``Builtin.denote_arrGet, ``Builtin.denote_vecGet, ``Builtin.denote_arrSet,
      ``Builtin.denote_vecSet, ``Builtin.denote_arith] do
    let saved ← saveState
    let c ← mkConstWithFreshMVarLevels n
    let (args, _, concl) ← forallMetaTelescopeReducing (← inferType c)
    if ← withConfig (fun c => { c with zetaDelta := true }) (isDefEq concl ty) then
      let p ← instantiateMVars (mkAppN c args)
      unless p.hasExprMVar do return p
    saved.restore
  throwError "lift: cannot show that this builtin succeeds{indentExpr ty}"

/-! ## Registration attributes -/

/-- A value rule (whose source is `tk v`) certifies its continuation `hk` at
the value, not for every value: the source's facts about the value must stay
available. -/
def checkValueRule (c : Name) : MetaM Unit := do
  forallTelescope (← getConstInfo c).type fun xs concl => do
    unless concl.isAppOfArity ``ExprCert 14 && concl.appArg!.getAppFn.isFVar do return
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.userName == `hk && (← whnfR d.type).isForall then
        throwError "lift: the value rule `{c}` must certify its continuation at its value: \
          `hk : ExprCert … (k v) R (tk v)`, not for every value"

private def registerAttr (attr : Name) (kind : RegKind) (descr : String) : IO Unit :=
  registerBuiltinAttribute {
    name := attr
    descr
    add := fun decl stx _ => do
      let lift ← realizeGlobalConstNoOverload stx[1]
      if kind == .rule then (checkValueRule decl).run'
      modifyEnv (registeredExt.addEntry · { lift, decl, kind }) }

initialize registerAttr `lift_rule .rule "a certificate rule of a lift"
initialize registerAttr `lift_base .base "a base type of a lift's language, for reflecting source types"

/-! ## Emission -/

/-- AST holes over empty types: blocks of operations that have none. -/
def fillEmptyHoles (r : RuleInst) : MetaM Unit := do
  for (_, m, bi) in r.args do
    if bi.isInstImplicit || (← m.mvarId!.isAssigned) then continue
    let ty ← instantiateMVars (← inferType m)
    if let .forallE n d body _ := ty then
      if ← isEmptyType d then
        unless ← isDefEq m (← absurdLam n d fun b => return body.instantiate1 b) do
          throwError "lift: cannot fill an empty hole of `{r.name}`"

def isSumCtorApp? (l : Lang) (e : Lean.Expr) :
    MetaM (Option (SumShape × CtorShape × Array Lean.Expr)) := do
  let e := e.consumeMData
  let some cName := e.getAppFn.constName? | return none
  let ty ← inferType e
  let some ss ← sumShape? l ty | return none
  let some cs := ss.ctors.find? (·.name == cName) | return none
  let allArgs := e.getAppArgs
  if allArgs.size != ss.params.size + cs.fields.size then return none
  return some (ss, cs, allArgs.extract ss.params.size allArgs.size)

def tryRepresent (goal : Lean.Expr) : M (Option Lean.Expr) := do
  let saved ← (saveState : MetaM Meta.SavedState)
  try
    match ← represent goal with
    | .ok p => return some p
    | .error _ =>
      (saved.restore : MetaM Unit)
      return none
  catch _ =>
    (saved.restore : MetaM Unit)
    return none

def hasSumRep (ss : SumShape) (v : Lean.Expr) : M (Option (Lean.Expr × Lean.Expr)) := do
  let l := (← read).lang
  let xm ← mkFreshExprMVar (l.val ss.sumTp)
  let goal ← mkEq xm (mkApp ss.erase v)
  if let some p ← tryRepresent goal then
    return some (← instantiateMVars xm, p)
  return none

structure MatchInfo where
  ss : SumShape
  discr : Lean.Expr
  discrIdx : Nat
  eqRemIdx? : Option Nat

def matchSumApp? (l : Lang) (e : Lean.Expr) : MetaM (Option MatchInfo) := do
  let e := e.consumeMData.headBeta
  if (e.isAppOf ``Empty.elim || e.isAppOf ``PEmpty.elim) && e.getAppNumArgs >= 2 then
    let discr := e.getArg! 1
    let some ss ← sumShape? l (← inferType discr) | return none
    return some { ss, discr, discrIdx := 1, eqRemIdx? := none }
  if let some ma ← matchMatcherApp? e (alsoCasesOn := true) then
    if ma.discrs.size == 1 then
      let discr := ma.discrs[0]!
      let some ss ← sumShape? l (← inferType discr) | return none
      let discrIdx := ma.params.size + 1
      let remStart := ma.params.size + 2 + ma.alts.size
      let mut eqRemIdx? : Option Nat := none
      for idx in 0...<ma.remaining.size do
        let remTy ← inferType ma.remaining[idx]!
        if ← isDefEq remTy (← mkEq discr discr) then
          eqRemIdx? := some (remStart + idx)
          break
      return some { ss, discr, discrIdx, eqRemIdx? }
  if let some n := e.getAppFn.constName? then
    if let some (.recInfo ri) := (← getEnv).find? n then
      if ri.numIndices == 0 && e.getAppNumArgs > ri.getMajorIdx then
        let discr := e.getArg! ri.getMajorIdx
        let some ss ← sumShape? l (← inferType discr) | return none
        return some { ss, discr, discrIdx := ri.getMajorIdx, eqRemIdx? := none }
  return none

def unfoldAuxConst (e : Lean.Expr) : MetaM Lean.Expr := do
  let some n := e.getAppFn.constName? | return e
  let env ← getEnv
  let some ci := env.find? n | return e
  let some val := ci.value? | return e
  let unfolded := (val.instantiateLevelParams ci.levelParams e.getAppFn.constLevels!).beta e.getAppArgs
  return (← whnfCore unfolded).headBeta

def reduceMatchBranch (raw : Lean.Expr) : MetaM Lean.Expr := do
  match ← reduceMatcher? raw with
  | .reduced e => return e.headBeta
  | _ =>
    let raw' ← whnfCore raw
    let mut res ← if raw' != raw then pure raw'.headBeta else unfoldAuxConst raw
    if let some n := res.getAppFn.constName? then
      if match n with | .str _ s => s.startsWith "_sparseCasesOn" | _ => false then
        res ← unfoldAuxConst res
    return res

def mkHList (l : Lang) (tps : List Lean.Expr) (vs : List Lean.Expr) : MetaM Lean.Expr := do
  let tpT := l.tp
  let V := mkApp2 (mkConst ``Language.Model.V) l.L l.model
  let mut h ← mkAppOptM ``HList.nil #[tpT, V]
  let mut rest ← mkAppOptM ``List.nil #[tpT]
  for (tp, v) in (tps.zip vs).reverse do
    h ← mkAppOptM ``HList.cons #[tpT, V, tp, rest, v, h]
    rest ← mkAppOptM ``List.cons #[tpT, tp, rest]
  return h

def wrapLitUnit (γ o R t : Lean.Expr) (body : Lean.Expr → M Lean.Expr) : M Lean.Expr := do
  let l := (← read).lang
  let unitTp := l.tpC ``Tp.unit
  let r ← RuleInst.new ``ExprCert.lit
  setBase r γ o R
  r.set `tp (l.dataC ``DataTp.unit)
  r.set `v (mkConst ``Unit.unit)
  r.set `t t
  concludeIn r γ o R
  let k ← r.arg `k
  withLetDecl `u (l.val unitTp) (mkConst ``Unit.unit) fun u => do
    let p ← withAtom u (body u)
    let e := (← instantiateMVars (← inferType p)).getArg! 11
    unless ← isDefEq k (.lam `u (l.val unitTp) (e.abstract #[u]) .default) do
      throwError "lift: internal error closing unit literal continuation"
    r.set `hk (← mkLetFVars #[u] p)
  r.finish

def wrapBuiltin (b : Lean.Expr) (argTps argVals : List Lean.Expr)
    (resTp resVal : Lean.Expr) (varName : Name) (γ o R t : Lean.Expr)
    (body : Lean.Expr → M Lean.Expr) : M Lean.Expr := do
  let l := (← read).lang
  let args ← mkHList l argTps argVals
  let r ← RuleInst.new ``ExprCert.builtin
  setBase r γ o R
  r.set `b b
  r.set `args args
  r.set `r resVal
  r.set `t t
  concludeIn r γ o R
  let hbTy ← instantiateMVars (← inferType (← r.arg `hb))
  r.set `hb (← builtinSucceeds hbTy)
  let k ← r.arg `k
  withLetDecl varName (l.val resTp) resVal fun w => do
    let p ← withAtom w (body w)
    let e := (← instantiateMVars (← inferType p)).getArg! 11
    unless ← isDefEq k (.lam varName (l.val resTp) (e.abstract #[w]) .default) do
      throwError "lift: internal error closing builtin continuation"
    r.set `hk (← mkLetFVars #[w] p)
  r.finish

def packPayloadAtoms (items : List (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr))
    (γ o R t : Lean.Expr) (cont : Lean.Expr → Lean.Expr → M Lean.Expr) : M Lean.Expr := do
  let l := (← read).lang
  match items with
  | [] =>
    wrapLitUnit γ o R t fun u => do
      cont u (← mkEqRefl (mkConst ``Unit.unit))
  | [(atom, _, _, eqPf)] =>
    cont atom eqPf
  | (atom, _, tp, eqPf) :: rest =>
    let rTp := packProdTp l (rest.map (·.2.2.1))
    packPayloadAtoms rest γ o R t fun rAtom rEqPf => do
      let b := mkApp3 (mkConst ``Builtin.pair) l.L tp rTp
      let pTp := mkApp2 (l.tpC ``Tp.prod) tp rTp
      let prodMk := mkApp2 (mkConst ``Prod.mk [Level.zero, Level.zero]) (l.val tp) (l.val rTp)
      let pVal := mkApp2 prodMk atom rAtom
      wrapBuiltin b [tp, rTp] [atom, rAtom] pTp pVal `p γ o R t fun pAtom => do
        let pEq ← mkCongr (← mkCongrArg prodMk eqPf) rEqPf
        cont pAtom pEq

def astUsesBVar (e : Lean.Expr) (depth : Nat := 0) : Bool :=
  match e with
  | .forallE _ _ b _ => astUsesBVar b (depth + 1)
  | _ => if e.isAppOfArity ``ExprCert 14 then (e.getArg! 11).hasLooseBVar depth else true

mutual

/-- Certify the computation `s` in context `γ`, returning object type `o`,
with results related by `R`. -/
partial def trComp (s γ o R : Lean.Expr) : M Lean.Expr := do
  let s := (← instantiateMVars s).consumeMData.headBeta
  if let .letE n ty v b nd := s then
    if v.isLambda && (← isFree (← inferType (← etaExpand v)).getForallBody) then
      return ← trJoin n ty v b s γ o R
    if ← isAtom v then
      return ← trComp (b.instantiate1 v) γ o R
    if !(← isObj ty) then
      if b.hasLooseBVar 0 then
        if let some ss ← sumShape? (← read).lang ty then
          if (← hasSumRep ss v).isNone then
            return ← bindSumValue v (fun v' => .letE n ty v' b nd) γ o R
      return ← trComp (b.instantiate1 v) γ o R
    return ← bindValue v (fun v' => .letE n ty v' b nd) γ o R
  let f := s.getAppFn
  let as := s.getAppArgs
  if f.isConstOf ``Pure.pure && as.size == 4 then
    let v := as[3]!
    if v.isAppOfArity ``ForInStep.yield 2 || v.isAppOfArity ``ForInStep.done 2 then
      return ← trStep v (fun v' => mkAppN f (as.set! 3 v')) γ o R
    let vTy ← inferType v
    let obj ← isObj vTy
    if obj && !(← isAtom v) then return ← bindValue v (mkAppN f <| as.set! 3 ·) γ o R
    unless obj do
      if let some ss ← sumShape? (← read).lang vTy then
        if (← hasSumRep ss v).isNone then
          return ← bindSumValue v (mkAppN f <| as.set! 3 ·) γ o R
    let r ← RuleInst.new ``ExprCert.ret
    setBase r γ o R
    r.set `a v
    concludeIn r γ o R
    unless obj do
      match ← represent (← instantiateMVars (← inferType (← r.arg `hR))) with
      | .ok p => r.set `hR p
      | .error t =>
        let swap (y : Lean.Expr) := mkAppN f <| as.set! 3 (v.replace fun e => if e == t then some y else none)
        return ← bindValue t swap γ o R
    discharge r
    return ← r.finish
  if f.isConstOf ``Bind.bind && as.size == 6 then
    let x := as[4]!.consumeMData.headBeta
    if x.isAppOfArity ``Pure.pure 4 then
      return ← trComp (mkApp as[5]! x.appArg!) γ o R
    let as := as.set! 5 (dropDeadLets as[5]!)
    return ← trHead x (some as[5]!) (mkAppN f <| as.set! 4 ·) γ o R
  trHead s none id γ o R

/-- A loop body's last step, `pure (.yield a)` or `pure (.done a)`: the next
state, and whether to continue. `rebuild` puts a replacement for the step
back into the source. -/
partial def trStep (v : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr) (γ o R : Lean.Expr) :
    M Lean.Expr := do
  let a := v.appArg!
  let withA (y : Lean.Expr) := rebuild (mkApp v.appFn! y)
  let aTy ← inferType a
  if (← isObj aTy) && !(← isAtom a) then return ← bindValue a withA γ o R
  if let some ss ← sumShape? (← read).lang aTy then
    if (← hasSumRep ss a).isNone then
      return ← bindSumValue a withA γ o R
  let r ← RuleInst.new
    (if v.isAppOf ``ForInStep.yield then ``ExprCert.yield else ``ExprCert.done)
  setBase r γ o R
  r.set `a a
  concludeIn r γ o R
  match ← represent (← instantiateMVars (← inferType (← r.arg `hR))) with
  | .ok p => r.set `hR p
  | .error t =>
    return ← bindValue t (fun y => withA (a.replace fun e => if e == t then some y else none)) γ o R
  discharge r
  r.finish

/-- Certify the computation `x`, followed by `cont` if present. `rebuild`
puts a replacement for `x` back into the whole source. -/
partial def trHead (x : Lean.Expr) (cont : Option Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
    (γ o R : Lean.Expr) : M Lean.Expr := do
  let x := x.consumeMData.headBeta
  let f := x.getAppFn
  if (← read).wrappers.any f.isConstOf then
    let some x' ← unfoldDefinition? x | unsupported "operation wrapper" x
    return ← trHead x' cont rebuild γ o R
  if f.isConstOf ``dite && x.getAppNumArgs == 5 then
    return ← trDite x cont rebuild γ o R
  if let some p ← trMatch? x cont rebuild γ o R then return p
  let entries := (← entriesFor f).filter fun e => !e.isValue && match e.kind with
    | some .bind => cont.isSome
    | some .tail => cont.isNone
    | _ => true
  for e in entries do
    if let some p ← applyEntry e x rebuild cont γ o R then return p
  noMatch entries x
  if let some c := f.constName? then
    if ← isMatcher c then
      throwError "lift: pattern matching (including destructuring) is not supported{indentExpr x}"
    throwError "lift: call to `{c}`, which is neither a listed helper nor an operation{indentExpr x}"
  unsupported "construct" x

/-- Bind the value `v` to a variable, then continue with `rebuild` applied to
it. -/
partial def bindValue (v : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr) (γ o R : Lean.Expr) :
    M Lean.Expr := do
  let v := v.consumeMData
  if let some p ← trPureMatch? v rebuild γ o R then return p
  let mut entries := (← entriesFor v.getAppFn).filter (·.isValue)
  if let some xs := vecLitElems? v then
    entries := entries.push (← vecLitEntry (← read).lang xs.size)
  for e in entries do
    if let some p ← applyEntry e v rebuild none γ o R then return p
  noMatch entries v
  unsupported "value" v

partial def bindSumValue (v : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr) (γ o R : Lean.Expr) :
    M Lean.Expr := do
  let v := v.consumeMData
  if let some p ← trPureMatch? v rebuild γ o R then return p
  let l := (← read).lang
  let some (ss, cs, fieldArgs) ← isSumCtorApp? l v | unsupported "value" v
  for j in 0...<cs.fields.size do
    let f := cs.fields[j]!
    if f.isProp then continue
    let arg := fieldArgs[j]!
    let swap (y : Lean.Expr) :=
      rebuild (mkAppN v.getAppFn (v.getAppArgs.set! (ss.params.size + j) y))
    if f.isObj then
      if !(← isAtom arg) then
        return ← bindValue arg swap γ o R
    else
      let xm ← mkFreshExprMVar (l.val f.tp)
      let goal ← mkEq xm (mkApp f.erase arg)
      if (← tryRepresent goal).isNone then
        if (← sumShape? l f.ty).isSome then
          return ← bindSumValue arg swap γ o R
        match ← represent goal with
        | .ok _ => pure ()
        | .error t =>
          let swapT (y : Lean.Expr) := swap (arg.replace fun e => if e == t then some y else none)
          return ← bindValue t swapT γ o R
  let mut items : List (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := []
  for j in 0...<cs.fields.size do
    let f := cs.fields[j]!
    if f.isProp then continue
    let arg := fieldArgs[j]!
    if f.isObj then
      items := items ++ [(arg, arg, f.tp, ← mkEqRefl arg)]
    else
      let xm ← mkFreshExprMVar (l.val f.tp)
      let erVal := mkApp f.erase arg
      let goal ← mkEq xm erVal
      let some pf ← tryRepresent goal |
        throwError "lift: cannot represent field{indentExpr arg}\nof{indentExpr v}"
      items := items ++ [(← instantiateMVars xm, erVal, f.tp, pf)]
  let wholeSrc := rebuild v
  let tsLen := mkApp2 (mkConst ``List.length [Level.zero]) l.tp ss.tsExpr
  let finI := mkApp3 (mkConst ``Fin.mk) tsLen (mkNatLit cs.index)
    (mkNatLtProof cs.index ss.ctors.size)
  let injB := mkApp3 (mkConst ``Builtin.inj) l.L ss.tsExpr finI
  let injFn := mkApp4 (mkConst ``Tp.inj) l.base
    (mkApp2 (mkConst ``Language.Model.denote) l.L l.model) ss.tsExpr finI
  packPayloadAtoms items γ o R wholeSrc fun payloadAtom payloadEq => do
    let resVal := mkApp injFn payloadAtom
    wrapBuiltin injB [cs.payloadTp] [payloadAtom] ss.sumTp resVal `s γ o R wholeSrc fun w => do
      let hwRaw ← mkCongrArg injFn payloadEq
      let hw := mkApp2 (mkConst ``id [Level.zero]) (← mkEq w (mkApp ss.erase v)) hwRaw
      let g : Ghost := { var := v, rep := w, proof := hw }
      withReader (fun c => { c with ghosts := c.ghosts.push g })
        (trComp wholeSrc γ o R)

partial def unpackAndTr (rtFields : List (Lean.Expr × FieldShape)) (pVar : Lean.Expr)
    (branchSrc γ out Ri : Lean.Expr)
    (objSubst : Array (Lean.Expr × Lean.Expr) := #[]) (newGhosts : Array Ghost := #[]) :
    M Lean.Expr := do
  let l := (← read).lang
  match rtFields with
  | [] =>
    let xs := objSubst.map (·.1)
    let vs := objSubst.map (·.2)
    let src' := branchSrc.replaceFVars xs vs
    withReader (fun c => { c with ghosts := c.ghosts ++ newGhosts })
      (trComp src' γ out Ri)
  | [(x, f)] =>
    let mut objSubst := objSubst
    let mut newGhosts := newGhosts
    if f.isObj then
      objSubst := objSubst.push (x, pVar)
    else
      let erVal := mkApp f.erase x
      let eqPf := mkApp2 (mkConst ``id [Level.zero]) (← mkEq pVar erVal) (← mkEqRefl pVar)
      newGhosts := newGhosts.push { var := x, rep := pVar, proof := eqPf }
    unpackAndTr [] pVar branchSrc γ out Ri objSubst newGhosts
  | (x, f) :: rest =>
    let rTp := packProdTp l (rest.map (·.2.tp))
    let pTp := mkApp2 (l.tpC ``Tp.prod) f.tp rTp
    let fstB := mkApp3 (mkConst ``Builtin.fst) l.L f.tp rTp
    let sndB := mkApp3 (mkConst ``Builtin.snd) l.L f.tp rTp
    let fstVal := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) (l.val f.tp) (l.val rTp) pVar
    let sndVal := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) (l.val f.tp) (l.val rTp) pVar
    wrapBuiltin fstB [pTp] [pVar] f.tp fstVal f.name γ out Ri branchSrc fun v0 => do
      let mut objSubst := objSubst
      let mut newGhosts := newGhosts
      if f.isObj then
        objSubst := objSubst.push (x, v0)
      else
        let erVal := mkApp f.erase x
        let eqPf := mkApp2 (mkConst ``id [Level.zero]) (← mkEq v0 erVal) (← mkEqRefl v0)
        newGhosts := newGhosts.push { var := x, rep := v0, proof := eqPf }
      let sndName := match rest with
        | [(_, fLast)] => fLast.name
        | _ => `rest
      wrapBuiltin sndB [pTp] [pVar] rTp sndVal sndName γ out Ri branchSrc fun pRest => do
        unpackAndTr rest pRest branchSrc γ out Ri objSubst newGhosts

partial def trMatchCore (x : Lean.Expr) (info : MatchInfo) (isPureVal : Bool)
    (cont : Option Lean.Expr) (rebuild : Lean.Expr → Lean.Expr) (γ o R : Lean.Expr) :
    M Lean.Expr := do
  let ctx ← read
  let l := ctx.lang
  let ss := info.ss
  let discr := info.discr
  let mkRaw (t : Lean.Expr) (heq? : Option Lean.Expr) : Lean.Expr :=
    let as := x.getAppArgs.set! info.discrIdx t
    let as := if discr.isFVar then
      as.mapIdx fun idx a => if idx > info.discrIdx then a.replaceFVar discr t else a
    else as
    let as := match info.eqRemIdx?, heq? with
      | some idx, some heq => as.set! idx heq
      | _, _ => as
    mkAppN x.getAppFn as
  let some (vDiscr, hDiscr) ← hasSumRep ss discr | do
    return ← bindSumValue discr (fun d' => rebuild (mkRaw d' none)) γ o R
  let (α', srcExpr, rule, out, Ri) ←
    if isPureVal then
      let α' ← inferType x
      let freeTy ← mkAppOptM ``Free #[ctx.Γ', ctx.F, none, γ]
      let pureX ← mkAppOptM ``Pure.pure #[freeTy, none, α', x]
      let (out, Ri) ← relFor l α'
      pure (α', pureX, ``ExprCert.match_val, out, Ri)
    else if cont.isSome then
      let (_, _, α') ← asFree (← inferType x)
      let (out, Ri) ← relFor l α'
      pure (α', x, ``ExprCert.match, out, Ri)
    else
      let (_, _, α') ← asFree (← inferType x)
      pure (α', x, ``ExprCert.match_tail, o, R)
  let casesName := mkCasesOnName ss.indName
  let casesInfo ← getConstInfo casesName
  let indInfo ← getConstInfoInduct ss.indName
  let casesLevels :=
    if casesInfo.levelParams.length == indInfo.levelParams.length + 1 then Level.zero :: ss.levels
    else ss.levels
  let V := mkApp2 (mkConst ``Language.Model.V) l.L l.model
  let (bs, hb) ←
    if ss.ctors.isEmpty then
      let bs := mkApp4 (mkConst ``Branches.nil) l.L V γ out
      let sel ← mkAppOptM ``Branches.select #[l.L, l.model, γ, out, ss.tsExpr, bs, vDiscr]
      let certTy ← mkAppOptM ``ExprCert
        #[l.L, l.model, ctx.Γ', ctx.F, none, ctx.sim, γ, γ, out, α', ctx.heap, sel, Ri, srcExpr]
      let motive ← withLocalDeclD `u ss.ty fun u => mkLambdaFVars #[u] certTy
      let hb := mkAppN (mkConst casesName casesLevels) (ss.params ++ #[motive, discr])
      pure (bs, hb)
    else
      let mkSrcWith (t : Lean.Expr) (heq? : Option Lean.Expr) : Lean.Expr :=
        let raw := mkRaw t heq?
        if isPureVal then mkApp srcExpr.appFn! raw else raw
      let mut branchExprs : Array Lean.Expr := #[]
      let mut altPfs : Array Lean.Expr := #[]
      for cs in ss.ctors do
        let cInfo ← getConstInfoCtor cs.name
        let mut cTy := cInfo.type.instantiateLevelParams cInfo.levelParams ss.levels
        for p in ss.params do
          let .forallE _ _ b _ ← whnf cTy | throwError "lift: internal error in match branch"
          cTy := b.instantiate1 p
        let rec buildBranch (k : Nat) (fTy : Lean.Expr) (xs : Array Lean.Expr) :
            M (Lean.Expr × Lean.Expr) := do
          if k == 0 then
            let ctorApp := mkAppN (mkConst cs.name ss.levels) (ss.params ++ xs)
            let propHyps := (xs.zip cs.fields).filterMap fun (v, f) =>
              if f.isProp then some v else none
            let rtFields := (xs.zip cs.fields).filter (!·.2.isProp)
            let runInner (heq? : Option Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
              let extraHyps := match heq? with | some h => propHyps.push h | none => propHyps
              let raw := mkRaw ctorApp heq?
              let reduced ← reduceMatchBranch raw
              if reduced == raw then
                throwError "lift: cannot reduce match branch{indentExpr raw}"
              let branchSrc := if isPureVal then mkApp srcExpr.appFn! reduced else reduced
              withReader (fun c => { c with hyps := c.hyps ++ extraHyps }) do
                if rtFields.isEmpty then
                  let unitTp := l.tpC ``Tp.unit
                  withLetDecl `u (l.val unitTp) (mkConst ``Unit.unit) fun u => do
                    let p ← withAtom u (trComp branchSrc γ out Ri)
                    let e := (← instantiateMVars (← inferType p)).getArg! 11
                    let bi := .lam `u (l.val unitTp) (e.abstract #[u]) .default
                    return (bi, ← mkLetFVars #[u] p)
                else if rtFields.size == 1 then
                  let (x0, f0) := rtFields[0]!
                  if f0.isObj then
                    let p ← withAtom x0 (trComp branchSrc γ out Ri)
                    let e := (← instantiateMVars (← inferType p)).getArg! 11
                    let bi := .lam f0.name (l.val f0.tp) (e.abstract #[x0]) .default
                    return (bi, p)
                  else
                    let erVal := mkApp f0.erase x0
                    withLetDecl f0.name (l.val f0.tp) erVal fun v0 => do
                      let eqPf := mkApp2 (mkConst ``id [Level.zero]) (← mkEq v0 erVal) (← mkEqRefl v0)
                      let g : Ghost := { var := x0, rep := v0, proof := eqPf }
                      let p ← withAtom v0
                        (withReader (fun c => { c with ghosts := c.ghosts.push g })
                          (trComp branchSrc γ out Ri))
                      let e := (← instantiateMVars (← inferType p)).getArg! 11
                      let bi := .lam f0.name (l.val f0.tp) (e.abstract #[v0]) .default
                      return (bi, ← mkLetFVars #[v0] p)
                else
                  let rtVals := rtFields.toList.map fun (v, f) =>
                    (if f.isObj then v else mkApp f.erase v, f.tp)
                  let (packedVal, _) := packProdVal l rtVals
                  withLetDecl `p (l.val cs.payloadTp) packedVal fun pVar => do
                    let p ← withAtom pVar (unpackAndTr rtFields.toList pVar branchSrc γ out Ri)
                    let e := (← instantiateMVars (← inferType p)).getArg! 11
                    let bi := .lam `p (l.val cs.payloadTp) (e.abstract #[pVar]) .default
                    return (bi, ← mkLetFVars #[pVar] p)
            let (bi, pf) ←
              if info.eqRemIdx?.isSome then
                withLocalDeclD `h (← mkEq discr ctorApp) fun heq => do
                  let (bi, pf) ← runInner (some heq)
                  return (bi, ← mkLambdaFVars #[heq] pf)
              else
                runInner none
            if xs.any (fun v => bi.containsFVar v.fvarId!) then
              throwError "lift: internal error, match branch leaked source field{indentExpr bi}"
            return (bi, ← mkLambdaFVars xs pf)
          else
            let .forallE n d b _ ← whnf fTy | throwError "lift: internal error in match branch"
            withLocalDeclD n d fun v => buildBranch (k - 1) (b.instantiate1 v) (xs.push v)
        let (bi, altPf) ← buildBranch cInfo.numFields cTy #[]
        branchExprs := branchExprs.push bi
        altPfs := altPfs.push altPf
      let mut bs := mkApp4 (mkConst ``Branches.nil) l.L V γ out
      let mut restTps ← mkAppOptM ``List.nil #[l.tp]
      for (b, t) in (branchExprs.toList.zip ss.compTps).reverse do
        bs := mkApp8 (mkConst ``Branches.cons) l.L V γ out t restTps b bs
        restTps ← mkAppOptM ``List.cons #[l.tp, t, restTps]
      let motiveCases ← withLocalDeclD `t ss.ty fun t => do
        let sel ← mkAppOptM ``Branches.select #[l.L, l.model, γ, out, ss.tsExpr, bs, mkApp ss.erase t]
        if info.eqRemIdx?.isSome then
          withLocalDeclD `h (← mkEq discr t) fun heq => do
            let sT := mkSrcWith t (some heq)
            let cTy ← mkAppOptM ``ExprCert
              #[l.L, l.model, ctx.Γ', ctx.F, none, ctx.sim, γ, γ, out, α', ctx.heap, sel, Ri, sT]
            mkLambdaFVars #[t] (← mkForallFVars #[heq] cTy)
        else
          let sT := mkSrcWith t none
          let cTy ← mkAppOptM ``ExprCert
            #[l.L, l.model, ctx.Γ', ctx.F, none, ctx.sim, γ, γ, out, α', ctx.heap, sel, Ri, sT]
          mkLambdaFVars #[t] cTy
      let mut hb' := mkAppN (mkConst casesName casesLevels) (ss.params ++ #[motiveCases, discr] ++ altPfs)
      if info.eqRemIdx?.isSome then
        hb' := mkApp hb' (← mkEqRefl discr)
      let motiveEq ← withLocalDeclD `w (l.val ss.sumTp) fun w => do
        let sel ← mkAppOptM ``Branches.select #[l.L, l.model, γ, out, ss.tsExpr, bs, w]
        mkLambdaFVars #[w] (← mkAppOptM ``ExprCert
          #[l.L, l.model, ctx.Γ', ctx.F, none, ctx.sim, γ, γ, out, α', ctx.heap, sel, Ri, srcExpr])
      let hb ← mkNdrec (mkApp ss.erase discr) vDiscr motiveEq hb' (← mkEqSymm hDiscr)
      pure (bs, hb)
  let r ← RuleInst.new rule
  setBase r γ o R
  r.set `ts ss.tsExpr
  r.set `v vDiscr
  r.set `bs bs
  if isPureVal then
    r.set `out out
    r.set `Ri Ri
    r.set `a x
    r.set `tk cont.get!
  else if cont.isSome then
    r.set `out out
    r.set `Ri Ri
    r.set `s x
    r.set `tk cont.get!
  else
    r.set `s x
  concludeIn r γ o R
  r.set `hb hb
  discharge r
  r.finish

partial def trMatch? (x : Lean.Expr) (cont : Option Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
    (γ o R : Lean.Expr) : M (Option Lean.Expr) := do
  let l := (← read).lang
  let some info ← matchSumApp? l x | return none
  return some (← trMatchCore x info false cont rebuild γ o R)

partial def trPureMatch? (v : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
    (γ o R : Lean.Expr) : M (Option Lean.Expr) := do
  let l := (← read).lang
  let some info ← matchSumApp? l v | return none
  let vTy ← inferType v
  let tk ← withLocalDeclD `y vTy fun y => mkLambdaFVars #[y] (rebuild y)
  unless ← isTypeCorrect tk do return none
  return some (← trMatchCore v info true (some tk) rebuild γ o R)

/-- Apply a table entry to the source term `x`, or fail to match. -/
partial def applyEntry (e : Entry) (x : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
    (cont : Option Lean.Expr) (γ o R : Lean.Expr) : M (Option Lean.Expr) := do
  if let some kind := e.kind then return ← applyRule e.rule kind x rebuild γ o R
  let (ms, _, body) ← lambdaMetaTelescope e.pattern
  unless ← matchDefEq body x do return none
  let vals ← ms.mapM instantiateMVars
  -- Operands that are not variables are bound first, one at a time.
  for i in 0...<vals.size do
    let ty ← instantiateMVars (← inferType ms[i]!)
    if (← isObjType (← read).lang ty) && !(← isAtom vals[i]!) then
      let swap (y : Lean.Expr) := rebuild (e.pattern.beta (vals.set! i y))
      return some (← bindValue vals[i]! swap γ o R)
    if e.rule == ``ExprCert.app then
      if let some ss ← sumShape? (← read).lang ty then
        if (← hasSumRep ss vals[i]!).isNone then
          let swap (y : Lean.Expr) := rebuild (e.pattern.beta (vals.set! i y))
          return some (← bindSumValue vals[i]! swap γ o R)
  let (rule, args) ← match e.isValue, cont with
    | false, none =>
      let some r := e.tailRule | throwError "lift: `{e.rule}` has no tail-position variant"
      pure (r, e.tailArgs)
    | _, _ => pure (e.rule, e.args)
  let r ← RuleInst.new rule
  setBase r γ o R
  -- Type variables become object types, but only where an argument uses them
  -- (a tail branch's result type is never reflected, so it may be any type).
  let used ← vals.mapIdxM fun i _ => args.anyM fun (_, f) =>
    lambdaTelescope f fun xs _ => do
      if h : i < xs.size then
        return (← instantiateMVars (f.beta xs)).containsFVar xs[i].fvarId!
      return false
  let argVals ← vals.mapIdxM fun i v => do
    if (← inferType v).isType && used[i]! then reflectTp (← read).lang v else pure v
  for (n, f) in args do
    r.set n (f.beta argVals)
    r.synthInstances
  if e.isValue then r.set `t (rebuild x)
  concludeIn r γ o R
  -- The conclusion's source must be the source.
  let .app _ src := r.concl | unreachable!
  unless ← matchDefEq src (rebuild x) do
    throwError "lift: `{rule}` does not match the source{indentExpr (rebuild x)}"
  setRels r
  if e.isValue then return some (← bindLet r x rebuild γ o R)
  discharge r
  return some (← r.finish)

/-- Bind the value `x` of a builtin, literal or value rule by a `let`, so that the
source's proofs about it (an array's size) stay valid, and certify the rest
at it: its premise `hk` is proved under the `let`. -/
partial def bindLet (r : RuleInst) (x : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
    (γ o R : Lean.Expr) : M Lean.Expr := do
  discharge r (skip := #[`hk])
  let k ← r.arg `k
  let .forallE kn dom _ _ ← whnfR (← instantiateMVars (← inferType k)) |
    throwError "lift: internal error, `{r.name}` has no continuation"
  -- Named after the source's `let`, if the value is one.
  let n := if let .letE n .. := rebuild x then n else `x
  withLetDecl n (← inferType x) x fun y => do
    let p ← withAtom y (trComp (rebuild y) γ o R)
    let e := (← instantiateMVars (← inferType p)).getArg! 11
    unless ← isDefEq k (.lam kn dom (e.abstract #[y]) .default) do
      throwError "lift: internal error, cannot close the continuation of `{r.name}`"
    -- `p` certifies the continuation `k` was just closed with, so its type is the premise's
    -- up to how types are spelled (`(model P).V t` in rules, the source's types here).
    -- Unifying the two would walk the whole rest of the AST at every `let`: depth and time
    -- linear in the rest of the body. The kernel checks the certificate.
    (← r.arg `hk).mvarId!.assign (← mkLetFVars #[y] p)
  r.finish

/-- A branch on a decidable proposition `if h : p then … else …`. Its
condition is computed by the builtin that decides `p`, and each branch is
certified under its side of `p`. -/
partial def trDite (x : Lean.Expr) (cont : Option Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
    (γ o R : Lean.Expr) : M Lean.Expr := do
  let as := x.getAppArgs
  let c ← mkAppOptM ``decide #[as[1]!, as[2]!]
  let entries := (← entriesFor (mkConst ``decide)).filter (·.isValue)
  -- The builtin and its operands, from a static entry's pattern or from a
  -- registered value rule's conclusion (a language's primitive).
  for e in entries do
    if e.kind.isNone then continue
    let l := (← read).lang
    let r0 ← RuleInst.new e.rule
    let as0 := r0.concl.getAppArgs
    unless (← isDefEq as0[0]! l.L) && (← isDefEq as0[1]! l.model) do continue
    r0.synthInstances
    unless ← matchDefEq r0.concl.appArg!.appArg! c do continue
    let ast ← instantiateMVars as0[11]!
    unless ast.isAppOfArity ``Expr.builtin 9 do continue
    -- Operands that are not variables are bound first.
    for (_, m, _) in r0.args do
      let v ← instantiateMVars m
      if v.hasExprMVar then continue
      if (← isObjType l (← instantiateMVars (← inferType m))) && !(← isAtom v) &&
          (x.find? (· == v)).isSome then
        let swap (y : Lean.Expr) := rebuild (x.replace fun t => if t == v then some y else none)
        return ← bindValue v swap γ o R
    let r ← RuleInst.new (if cont.isSome then ``ExprCert.dite else ``ExprCert.dite_tail)
    setBase r γ o R
    r.set `b (ast.getArg! 6)
    r.set `args (ast.getArg! 7)
    concludeIn r γ o R
    let .app _ src := r.concl | unreachable!
    unless ← matchDefEq src (rebuild x) do
      throwError "lift: `{r.name}` does not match the source{indentExpr (rebuild x)}"
    setRels r
    discharge r
    return ← r.finish
  for e in entries do
    if e.kind.isSome then continue
    let (ms, _, body) ← lambdaMetaTelescope e.pattern
    unless ← matchDefEq body c do continue
    let vals ← ms.mapM instantiateMVars
    for i in 0...<vals.size do
      let ty ← instantiateMVars (← inferType ms[i]!)
      if (← isObjType (← read).lang ty) && !(← isAtom vals[i]!) then
        let v := vals[i]!
        let swap (y : Lean.Expr) := rebuild (x.replace fun t => if t == v then some y else none)
        return ← bindValue v swap γ o R
    let r ← RuleInst.new (if cont.isSome then ``ExprCert.dite else ``ExprCert.dite_tail)
    setBase r γ o R
    let argVals ← vals.mapM fun v => do
      if (← inferType v).isType then reflectTp (← read).lang v else pure v
    for (n, f) in e.args do
      if n == `b || n == `args then r.set n (f.beta argVals)
    concludeIn r γ o R
    let .app _ src := r.concl | unreachable!
    unless ← matchDefEq src (rebuild x) do
      throwError "lift: `{r.name}` does not match the source{indentExpr (rebuild x)}"
    setRels r
    discharge r
    return ← r.finish
  throwError "lift: no builtin decides the condition{indentExpr as[1]!}"

/-- Apply a registered rule to the source term `x`, or fail to match. The
rule's conclusion fixes the language, context, result type and heap; its
source is matched against the source. -/
partial def applyRule (rule : Name) (kind : RuleKind) (x : Lean.Expr)
    (rebuild : Lean.Expr → Lean.Expr) (γ o R : Lean.Expr) : M (Option Lean.Expr) := do
  let c ← read
  let l := c.lang
  let r ← RuleInst.new rule
  let as := r.concl.getAppArgs
  -- The result relation is fixed only once the source is matched: a source
  -- whose result type mentions an operand (`Circuit.intOp op a b`) states it
  -- with the operand as the program wrote it, which may since have been bound
  -- to a variable.
  let fixed := #[(0, l.L), (1, l.model), (2, c.Γ'), (3, c.F), (5, c.sim), (6, γ), (7, γ),
    (8, o), (10, c.heap)]
  for (i, v) in fixed do
    unless ← isDefEq as[i]! v do return none
  r.synthInstances
  if kind == .value then
    -- The rule's value, matched against the source's. The continuation is
    -- the source itself: abstracting the value out of it is ill-typed where
    -- the source's proofs mention the value, which is only bound later, by a
    -- `let`. Rules sharing a head symbol (`+` on fields and on wires) differ
    -- in the continuation's domain.
    let pat := r.concl.appArg!.appArg!
    let tk ← withLocalDeclD `x (← inferType x) fun y => do mkLambdaFVars #[y] (rebuild x)
    unless ← isDefEq (← r.arg `tk) tk do return none
    unless ← matchDefEq pat x do return none
  else
    let src ← instantiateMVars r.concl.appArg!
    reflectResult r (if kind == .bind then src.getArg! 4 else src) x
  let src ← instantiateMVars r.concl.appArg!
  unless ← matchDefEq src (rebuild x) do return none
  unless ← isDefEq as[12]! R do return none
  for (_, m, bi) in r.args do
    if bi.isInstImplicit then continue
    let v ← instantiateMVars m
    if v.hasExprMVar then continue
    let mTy ← instantiateMVars (← inferType m)
    if (← isObjType l mTy) && !(← isAtom v) then
      unless (x.find? (· == v)).isSome do
        throwError "lift: cannot bind the operand{indentExpr v}\nof `{rule}`"
      let swap (y : Lean.Expr) := rebuild (x.replace fun t => if t == v then some y else none)
      return some (← bindValue v swap γ o R)
    if let some ss ← sumShape? l mTy then
      if (← hasSumRep ss v).isNone && (x.find? (· == v)).isSome then
        let needsRep ← r.args.anyM fun (_, pm, pbi) => do
          if !pbi.isExplicit then return false
          let pty ← instantiateMVars (← inferType pm)
          return pty.isApp && pty.appArg! == v
        if needsRep then
          let swap (y : Lean.Expr) := rebuild (x.replace fun t => if t == v then some y else none)
          return some (← bindSumValue v swap γ o R)
  setRels r
  if kind == .value then return some (← bindLet r x rebuild γ o R)
  discharge r
  return some (← r.finish)

/-- Types the rule leaves to the source, such as a hint's result type: if the
rule's source returns a type it leaves open, reflect the source's result type
into the rule's representation of it; if it returns the values of an unknown
object type, into that type. Types that cannot be reflected are rejected. -/
partial def reflectResult (r : RuleInst) (ruleSrc x : Lean.Expr) : M Unit := do
  let l := (← read).lang
  let (_, _, σR) ← asFree (← instantiateMVars (← inferType ruleSrc))
  let (_, _, σX) ← asFree (← inferType x)
  let σR ← instantiateMVars σR
  if σR.isMVar then
    for (_, m, _) in r.args do
      if ← m.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType m)
      if ty.isAppOf ``Lift.Rep && ty.appArg! == σR then
        let s ← reflectRep l σX
        if ← isDefEq (← inferType m) (← inferType s) then
          discard <| isDefEq m s
    return
  unless σR.isAppOfArity ``Language.Model.V 3 do return
  let t := σR.appArg!
  if t.isMVar then
    discard <| isDefEq t (← reflectTp l σX)
  else if t.isAppOfArity ``Subtype.val 3 && t.appArg!.isMVar then
    discard <| isDefEq t.appArg! (← reflectData l σX)

/-- Discharge the explicit premises of a rule instance. -/
partial def discharge (r : RuleInst) (skip : Array Name := #[]) : M Unit := do
  for (n, m, bi) in r.args do
    if !bi.isExplicit || skip.contains n || (← m.mvarId!.isAssigned) then continue
    let ty ← instantiateMVars (← inferType m)
    let p ← premise ty
    unless ← isDefEq m p do
      throwError "lift: premise `{n}` of `{r.name}` has type{indentExpr ty}\n\
        but its proof has type{indentExpr (← inferType p)}"
  fillEmptyHoles r

/-- Prove a premise: an expression certificate for a hole or continuation,
under binders; a function certificate in scope; a builtin's result; or a
relation between an AST value and a source term. Binders are AST variables
(atoms), hypotheses, or source variables without AST variables of their own
(ghosts), which are represented once all binders are known. An equation
between an atom and a variable is substituted. `unfold` rewrites the source
at the leaf (a definition's body for its name). -/
partial def premise (ty : Lean.Expr) (unfold : Lean.Expr → Lean.Expr := id)
    (pending : Array Lean.Expr := #[]) (rename : Name → Option Name := fun _ => none) :
    M Lean.Expr := do
  match ty with
  | .forallE n d b _ =>
    if (← isEmptyType d) && astUsesBVar b then
      return ← absurdLam n d fun x => return b.instantiate1 x
    let n := (rename n).getD ((sourceBinder b).getD n)
    withLocalDeclD n d fun x => do
      let rest := b.instantiate1 x
      if ← isProp d then
        if let some (v, y) ← substEq d then
          let p ← premise (rest.replaceFVar y v) unfold (pending.erase y) rename
          let motive ← mkLambdaFVars #[y] rest
          return ← mkLambdaFVars #[x] (← mkNdrec v y motive p x)
        let p ← withReader (fun c => { c with hyps := c.hyps.push x })
          (premise rest unfold pending rename)
        return ← mkLambdaFVars #[x] p
      if ← isObj d then
        return ← mkLambdaFVars #[x] (← withAtom x (premise rest unfold pending rename))
      mkLambdaFVars #[x] (← premise rest unfold (pending.push x) rename)
  | _ =>
    -- The source is unfolded first, so ghosts' projections in it are seen.
    let ty ← instantiateMVars ty
    let ty := if ty.isAppOfArity ``ExprCert 14 then mkApp ty.appFn! (unfold ty.appArg!) else ty
    let unfold := id
    let some y := pending[0]? | leaf ty unfold
    -- Represent the first ghost, then the others.
    let l := (← read).lang
    let (t, Rel) ← relFor l (← inferType y)
    let x ← mkFreshExprMVar (l.val t)
    let .ok p ← represent (mkApp2 Rel x y).headBeta |
      throwError "lift: cannot represent{indentExpr y}"
    let g : Ghost := { var := y, rep := ← instantiateMVars x, proof := p }
    withReader (fun c => { c with ghosts := c.ghosts.push g }) do
      -- A relation that equates the representative with a projection of the
      -- ghost (`x = w.val`): the projection is replaced by the atom throughout
      -- the source, types included.
      let fty ← whnf (← inferType p)
      if fty.isAppOfArity ``Eq 3 then
        let lhs := fty.appFn!.appArg!
        let rhs ← repOf fty.appArg!
        if ← isAtom lhs then
          let ty ← instantiateMVars ty
          let body ← kabstract ty rhs
          if body.hasLooseBVars then
            let motive ← withLocalDeclD `z (← inferType rhs) fun z => do
              mkLambdaFVars #[z] (body.instantiate1 z)
            let q ← premise (body.instantiate1 lhs) unfold pending[1:] rename
            return ← mkNdrec lhs rhs motive q p
      premise ty unfold pending[1:] rename

/-- The conclusion of a premise, once its binders are introduced. -/
partial def leaf (ty : Lean.Expr) (unfold : Lean.Expr → Lean.Expr) : M Lean.Expr := do
  if ty.isAppOfArity ``ExprCert 14 then
    let as := ty.getAppArgs
    return ← trComp (unfold as[13]!) as[6]! as[8]! as[12]!
  if ty.isAppOfArity ``FnCert 17 then
    let src := ty.appArg!
    -- A pure definition's source is stated by the rule (`fun y => pure (g y)`), up to how
    -- its types are spelled.
    let some i ← (← read).fns.findM? fun i =>
        return i.src == src || (i.pureDef.isSome && (← isDefEq i.src src)) |
      throwError "lift: no function certificate for{indentExpr src}"
    return i.cert
  let tyB := (← instantiateMVars ty).headBeta
  if tyB.isAppOfArity ``And 2 then
    let p ← leaf tyB.appFn!.appArg! unfold
    let q ← leaf (← instantiateMVars tyB.appArg!) unfold
    return mkApp4 (mkConst ``And.intro) (← instantiateMVars tyB.appFn!.appArg!)
      (← instantiateMVars tyB.appArg!) p q
  if ty.isAppOfArity ``Eq 3 then
    let lhs ← instantiateMVars ty.appFn!.appArg!
    -- An AST value to choose (`?x = erase a`) is the erasure's representative.
    unless lhs.isMVar do return ← builtinSucceeds ty
  match ← represent ty with
  | .ok p => return p
  | .error t => throwError "lift: cannot bind{indentExpr t}\nto relate it by{indentExpr ty}"

/-- A join point `let jp := fun y => body; rest`: a local closure. -/
partial def trJoin (n : Name) (ty v b s γ o R : Lean.Expr) : M Lean.Expr := do
  let ctx ← read
  let .lam _ yTy yBody _ := v | unsupported "join point" v
  if yBody.isLambda then
    throwError "lift: join points with several arguments are not supported; they come \
      from mutable variables{indentExpr v}"
  let l := ctx.lang
  let (inp, Ri) ← relFor l yTy
  let σ ← withLocalDeclD `y yTy fun y => do
    let (_, _, σ) ← asFree (← inferType (yBody.instantiate1 y))
    mkLambdaFVars #[y] σ
  let (out, Ro) ← relForDep l yTy σ
  let fnTp := mkApp2 (l.tpC ``Tp.fn) inp out
  let r ← RuleInst.new ``ExprCert.lam
  setBase r γ o R
  r.set `inp inp
  r.set `out out
  r.set `Ri Ri
  r.set `Ro Ro
  r.set `src v
  concludeIn r γ o R
  r.set `t s
  r.set `hb (← premise (← instantiateMVars (← inferType (← r.arg `hb))))
  -- The rest is certified with the join point as a plain local, substituted
  -- by a single beta-redex, so its definition is never duplicated.
  let hk ← withLocalDeclD n ty fun jS =>
    withLocalDeclD `h' (mkApp2 (mkConst ``Heap) l.L l.model) fun h' =>
    withLocalDeclD n (l.val fnTp) fun ref => do
    withLocalDeclD `hle (← mkAppM ``LE.le #[ctx.heap, h']) fun hle => do
    let certTy ← mkAppOptM ``FnCert
      #[l.L, l.model, ctx.Γ', ctx.F, none, ctx.sim, γ, γ, inp, out, yTy, σ, h', ref,
        Ri, Ro, jS]
    withLocalDeclD `hjp certTy fun hc => do
      let c ← withHeap h' hle <|
        withReader (fun x => { x with fns := x.fns.push { src := jS, cert := hc } })
          (trComp (b.instantiate1 jS) γ o R)
      let c ← instantiateMVars c
      return mkApp (← mkLambdaFVars #[jS] (← mkLambdaFVars #[h', ref, hle, hc] c)) v
  r.set `hk hk
  r.finish

end


/-! ## Programs -/

/-- A source definition `c`, instantiated at the language's parameters: the
term, its input type, its context, its result type as a function of the
argument, and its body. Parameters
are the binders before the argument; they are found by unifying the source's
effects with the language's `F`. -/
def sourceFn (c : Name) (F : Option Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ci ← getConstInfo c
  unless ci.levelParams.isEmpty do throwError "lift: `{c}` is universe polymorphic"
  let mut ty := ci.type
  let mut ps := #[]
  repeat
    let .forallE n d b bi ← whnfR ty | break
    if bi.isExplicit then break
    let m ← mkFreshExprMVar d (userName := n)
    ps := ps.push m
    ty := b.instantiate1 m
  let .forallE n τ body _ ← whnfR ty |
    throwError "lift: `{c}` must take exactly one argument"
  -- The result type may depend on the argument; the effects and context may not.
  let (E, γ, σ) ← withLocalDeclD n τ fun x => do
    let (E, γ, σ) ← asFree (body.instantiate1 x)
    if E.containsFVar x.fvarId! || γ.containsFVar x.fvarId! then
      throwError "lift: the effects or context of `{c}` depend on its argument"
    return (E, γ, ← mkLambdaFVars #[x] σ)
  match F with
  | some F =>
    unless ← isDefEq E F do
      throwError "lift: `{c}` is not over the language's effects{indentExpr E}"
  | none =>
    unless ps.isEmpty do throwError "lift: `{c}` takes parameters, but no language is given"
  let args ← ps.mapM instantiateMVars
  if args.any (·.hasExprMVar) then
    throwError "lift: cannot determine the parameters of `{c}` from the language"
  let some val := ci.value? | throwError "lift: `{c}` has no definition (a definition from another module must be `@[expose]`)"
  return (mkAppN (mkConst c) args, ← instantiateMVars τ, ← instantiateMVars γ,
    ← instantiateMVars σ, val.beta args)

/-- A pure source definition `c`, a constant or a function of one argument, instantiated at
its parameters: the term, its input type (`Unit` for a constant), its result type, its body
as a function of the argument, and whether it is a constant. `none` for a computation. -/
def pureSourceFn (c : Name) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Bool)) := do
  let ci ← getConstInfo c
  unless ci.levelParams.isEmpty do throwError "lift: `{c}` is universe polymorphic"
  let mut ty := ci.type
  let mut ps := #[]
  repeat
    let .forallE n d b bi ← whnfR ty | break
    if bi.isExplicit then break
    let m ← mkFreshExprMVar d (userName := n)
    ps := ps.push m
    ty := b.instantiate1 m
  let fnTy ← whnfR ty
  if let .forallE n τ σ _ := fnTy then
    if ← withLocalDeclD n τ fun x => isFree (σ.instantiate1 x) then return none
  else if ← isFree fnTy then return none
  let (τ, σ, isConst) ← match fnTy with
    | .forallE _ τ σ _ =>
      if σ.hasLooseBVars then
        throwError "lift: the result type of `{c}` depends on its argument"
      pure (τ, σ, false)
    | _ => pure (mkConst ``Unit, fnTy, true)
  if σ.isForall then throwError "lift: `{c}` must take at most one argument"
  if ps.any (fun p => p.hasExprMVar) && !ps.isEmpty then
    throwError "lift: cannot determine the parameters of the pure definition `{c}`"
  let some val := ci.value? | throwError "lift: `{c}` has no definition (a definition from another module must be `@[expose]`)"
  let key := mkConst c
  let val ← if isConst then withLocalDeclD `u τ fun u => mkLambdaFVars #[u] val
    else pure val
  return some (key, τ, σ, val, isConst)

/-- The context of a source: the same as the AST's. -/
def astCtx (γs : Lean.Expr) : M Lean.Expr := do
  let ctxTy := mkApp (mkConst ``Language.Ctx) (← read).lang.L
  unless ← isDefEq (← inferType γs) ctxTy do
    throwError "lift: the source's context{indentExpr γs}\nis not a context of the language"
  return γs

structure ProgCtx where
  /-- The entry point, at the language's parameters, and its body. -/
  entry : Lean.Expr
  val : Lean.Expr
  γ : Lean.Expr
  iT : Lean.Expr
  oT : Lean.Expr
  /-- The representation of the entry point's results, and its eraser,
  unfolded. -/
  rep : Option Lean.Expr
  ei : Option Lean.Expr
  eo : Lean.Expr

def ProgCtx.useRep (p : ProgCtx) : Bool := p.rep.isSome && p.ei.isNone

def setProgBase (r : RuleInst) (p : ProgCtx) : M Unit := do
  let c ← read
  setShared r
  r.set `γ p.γ
  r.set `γ' p.γ
  r.set `h c.heap
  r.set `iT p.iT
  r.set `oT p.oT
  if !p.useRep then
    let ei ← match p.ei with
      | some f => pure f
      | none => withLocalDeclD `x (c.lang.val (← mkAppM ``Subtype.val #[p.iT])) fun x => mkLambdaFVars #[x] x
    r.set `ei ei
  r.set `eo p.eo
  r.set `t p.entry

def binderName (f : Lean.Expr) : Name :=
  if let .lam n .. := f then n else `x

/-- Binder names of a definition's premise: the source's for its argument. -/
def defNames (val : Lean.Expr) : Name → Option Name
  | `r => some `self
  | `x | `y | `i | `v | `a => some (binderName val)
  | _ => none

/-- Replace a source definition applied to an argument by its body. -/
def unfoldSrc (src val : Lean.Expr) (t : Lean.Expr) : Lean.Expr :=
  if t.isApp && t.appFn! == src then val.beta #[t.appArg!] else t

partial def trProgram (p : ProgCtx) : List Name → M Lean.Expr
  | [] => do
    let r ← RuleInst.new (if p.useRep then ``ProgCert.main else ``ProgCert'.main)
    setProgBase r p
    r.set `hb (← premise (← instantiateMVars (← inferType (← r.arg `hb))) (unfoldSrc p.entry p.val)
      (rename := defNames p.val))
    r.finish
  | c :: cs => do
    if let some d ← pureSourceFn c then return ← trPure p c d cs
    let ctx ← read
    let l := ctx.lang
    let (src, τ, γs, σ, val) ← sourceFn c (if ctx.identity then none else some ctx.F)
    let δ ← astCtx γs
    let (inp, Ri) ← relFor l τ
    let (out, Ro) ← relForDep l τ σ
    let fnTp := mkApp2 (l.tpC ``Tp.fn) inp out
    let r ← RuleInst.new (if p.useRep then ``ProgCert.define else ``ProgCert'.define)
    setProgBase r p
    r.set `δ δ
    r.set `δ' γs
    r.set `inp inp
    r.set `out out
    r.set `Ri Ri
    r.set `Ro Ro
    r.set `src src
    r.set `hb (← premise (← instantiateMVars (← inferType (← r.arg `hb))) (unfoldSrc src val)
      (rename := defNames val))
    let hk ←
      withLocalDeclD `h' (mkApp2 (mkConst ``Heap) l.L l.model) fun h' =>
      withLocalDeclD (.mkSimple (match c with | .str _ s => s | .num _ n => toString n | .anonymous => "")) (l.val fnTp) fun ref => do
      withLocalDeclD `hle (← mkAppM ``LE.le #[ctx.heap, h']) fun hle => do
      let certTy ← mkAppOptM ``FnCert #[l.L, l.model, ctx.Γ', ctx.F, none, ctx.sim,
        δ, γs, inp, out, τ, σ, h', ref, Ri, Ro, src]
      withLocalDeclD `hc certTy fun hc => do
        let rest ← withHeap h' hle <|
          withReader (fun x => { x with fns := x.fns.push { src, cert := hc } })
            (trProgram p cs)
        mkLambdaFVars #[h', ref, hle, hc] rest
    r.set `hk hk
    r.finish
where
  /-- A pure definition, as a definition returning its value: `fun y => pure (g y)`, with
  results related to `g y` itself, so its calls are values (`ExprCert.appPure`). It is
  defined in the entry point's context. -/
  trPure (p : ProgCtx) (c : Name) :
      Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Bool → List Name → M Lean.Expr
  | (key, τ, σ, val, isConst), cs => do
    let ctx ← read
    let l := ctx.lang
    unless ← isObjType l σ do
      throwError "lift: the pure definition `{c}` must return an object type{indentExpr σ}"
    let (inp, Ri) ← relFor l τ
    let out ← reflectTp l σ
    let g (y : Lean.Expr) := if isConst then key else mkApp key y
    let m ← freeMonad (← forallTelescope (← inferType p.entry) fun _ b => pure b)
    let (src, Ro) ← withLocalDeclD `y τ fun y => do
      let src ← mkLambdaFVars #[y] (← mkAppOptM ``Pure.pure #[m, none, σ, g y])
      let Ro ← withLocalDeclD `v (l.val out) fun v => withLocalDeclD `a σ fun a => do
        mkLambdaFVars #[y, v, a] (mkAnd (← mkEq v a) (← mkEq a (g y)))
      return (src, Ro)
    -- The body is the definition's, at the argument.
    let unfold (t : Lean.Expr) : Lean.Expr := t.replace fun e =>
      if isConst then (if e == key then some (val.beta #[mkConst ``Unit.unit]) else none)
      else if e.isApp && e.appFn! == key then some (val.beta #[e.appArg!]) else none
    let fnTp := mkApp2 (l.tpC ``Tp.fn) inp out
    let r ← RuleInst.new (if p.useRep then ``ProgCert.define else ``ProgCert'.define)
    setProgBase r p
    r.set `δ p.γ
    r.set `δ' p.γ
    r.set `inp inp
    r.set `out out
    r.set `Ri Ri
    r.set `Ro Ro
    r.set `src src
    r.set `hb (← premise (← instantiateMVars (← inferType (← r.arg `hb))) unfold
      (rename := defNames val))
    let hk ←
      withLocalDeclD `h' (mkApp2 (mkConst ``Heap) l.L l.model) fun h' =>
      withLocalDeclD (.mkSimple (match c with | .str _ s => s | .num _ n => toString n | .anonymous => "")) (l.val fnTp) fun ref => do
      withLocalDeclD `hle (← mkAppM ``LE.le #[ctx.heap, h']) fun hle => do
      let certTy ← mkAppOptM ``FnCert #[l.L, l.model, ctx.Γ', ctx.F, none, ctx.sim,
        p.γ, p.γ, inp, out, τ, ← withLocalDeclD `y τ fun y => mkLambdaFVars #[y] σ, h', ref,
        Ri, Ro, src]
      withLocalDeclD `hc certTy fun hc => do
        let rest ← withHeap h' hle <|
          withReader (fun x =>
              { x with fns := x.fns.push { src, cert := hc, pureDef := some (key, isConst) } })
            (trProgram p cs)
        mkLambdaFVars #[h', ref, hle, hc] rest
    r.set `hk hk
    r.finish

/-- The constant at the head of `e`, if any. -/
def headConst (e : Lean.Expr) : Array Name := e.getAppFn.constName?.toArray

/-- Lift `entry`, with the given helpers in dependency order and operation
wrappers, by the lift `l.lift` (with its parameters `ps` as free variables),
or the identity lift. Adds `name.ast` and `name.cert`. -/
def liftWith (name entry : Name) (helpers wrappers : Array Name) (l : Lang)
    (F : Lean.Expr) (identity : Bool) (ps : Array Lean.Expr)
    (extra : Array Entry) (keyed : Array (Name × Entry)) (unfoldable : Array Name) :
    Term.TermElabM Unit := do
  let (src, τ, γs, σ, val) ← sourceFn entry (if identity then none else some F)
  -- The language's contexts, as the source's effects state them, so their
  -- instances are found.
  let Γ' := (← whnf (← inferType F)).bindingDomain!
  let entries := (← staticEntries l) ++ #[← iteEntry l Γ' F] ++ extra
  let mut table : Std.HashMap Name (Array Entry) := {}
  for e in entries do
    let n ← e.head
    table := table.insert n ((table.getD n #[]).push e)
  -- Counted loops, for every language.
  let loops ← [``ExprCert.forIn', ``ExprCert.forIn'_tail, ``ExprCert.forIn,
    ``ExprCert.forIn_tail].toArray.mapM fun r => (ruleEntry r : MetaM _)
  for (n, e) in keyed ++ loops do
    table := table.insert n ((table.getD n #[]).push e)
  let sim ← mkAppOptM ``Lift.simSpec #[none, none, l.lift]
  let ctx : Ctx :=
    { lang := l, Γ', F, sim, identity
      heap := mkApp2 (mkConst ``Heap.empty) l.L l.model, table, wrappers, unfoldable }
  let (p, prf) ← (show M _ from do
    let (oT, rep, eo) ← eraserForDep l τ σ
    let (iT, ei) ← if ← isObjType l τ then pure (← reflectData l τ, none)
      else if let some ss ← sumShape? l τ then pure (← dataOfTp l ss.sumTp, some ss.erase)
      else pure (← reflectData l τ, none)
    let p : ProgCtx :=
      { entry := src, val, γ := ← astCtx γs, iT, oT, rep, ei, eo }
    return (p, ← instantiateMVars (← trProgram p helpers.toList))).run ctx
  -- The AST, read off the certificate and generalized over the variable type.
  let prfTy ← instantiateMVars (← inferType prf)
  let astSpec :=
    if prfTy.isAppOf ``ProgCert' then prfTy.getArg! (prfTy.getAppNumArgs - 4)
    else prfTy.getArg! (prfTy.getAppNumArgs - 3)
  let (astVal, astTy) ←
    withLocalDecl `V .implicit (← mkArrow l.tp (mkSort Level.one)) fun V => do
      -- Values of the model, also where `Language.Model.V` was unfolded.
      let ast := astSpec.replace fun e =>
        if e.isAppOfArity ``Language.Model.V 2 then some V
        else if e.isAppOfArity ``Tp.denote 2 && e.appArg!.isAppOfArity ``Language.Model.denote 2 then
          some V
        else none
      if ast.find? (· == l.model) |>.isSome then
        throwError "lift: internal error, the generated AST depends on the model{indentExpr ast}"
      let ty ← mkAppOptM ``Program #[l.L, p.γ, p.iT, p.oT, V]
      return (← mkLambdaFVars #[V] ast, ← mkForallFVars #[V] ty)
  if astVal.hasFVar || astTy.hasFVar then
    throwError "lift: internal error, the generated AST depends on the language's \
      parameters{indentExpr astVal}"
  unless (← isTypeCorrect astVal) && (← isDefEq (← inferType astVal) astTy) do
    throwError "lift: internal error, the generated AST does not type-check{indentExpr astVal}"
  let astName := name ++ `ast
  -- Exposed, so other modules can unfold the AST, and compiled, so it can be evaluated, e.g. printed.
  let astDecl := Declaration.defnDecl
    { name := astName, levelParams := [], type := astTy, value := astVal
      hints := .regular 0, safety := .safe }
  addDecl astDecl (forceExpose := true)
  compileDecl astDecl
  let thm ←
    if let (some rep, true) := (p.rep, p.ei.isNone) then
      mkRule ``ProgramCert.of_progCert [(`L, l.L), (`M, l.model), (`ℓ, l.lift),
        (`γ, p.γ), (`iT, p.iT), (`oT, p.oT),
        (`r, rep), (`p, mkConst astName), (`t, src), (`hp, prf)]
    else
      let ei ← match p.ei with
        | some f => pure f
        | none => withLocalDeclD `x (l.val (← mkAppM ``Subtype.val #[p.iT])) fun x => mkLambdaFVars #[x] x
      mkRule ``ProgramCert'.of_progCert' [(`L, l.L), (`M, l.model), (`ℓ, l.lift),
        (`γ, p.γ), (`iT, p.iT), (`oT, p.oT),
        (`ei, ei), (`eo, p.eo), (`p, mkConst astName), (`t, src), (`hp, prf)]
  let thmTy ← instantiateMVars (← inferType thm)
  let thm ← mkLambdaFVars ps thm
  let thmTy ← mkForallFVars ps thmTy
  try
    addDecl <| .thmDecl { name := name ++ `cert, levelParams := [], type := thmTy, value := thm }
  catch ex =>
    throwError "lift: internal error, the generated certificate does not check:\n{ex.toMessageData}"

/-- Lift with the identity lift: the source is over a language's own
operations. -/
def liftIdentity (name entry : Name) (helpers wrappers : Array Name) :
    Term.TermElabM Unit := do
  let (_, _, _, _, _) ← sourceFn entry none
  let .forallE _ _ body _ ← whnfR (← getConstInfo entry).type | unreachable!
  let (E, _, _) ← asFree body
  unless E.isAppOfArity ``Language.denote 2 do
    throwError "lift: the source must be over a language's operations, got{indentExpr E}"
  let l : Lang := { L := E.getArg! 0, model := E.getArg! 1
                    lift := mkApp2 (mkConst ``Lift.id) (E.getArg! 0) (E.getArg! 1) }
  let unfoldable := headConst l.L ++ headConst l.model ++ #[``Lift.id, ``Lift.simSpec]
  liftWith name entry helpers wrappers l E true #[] #[← opEntry l] #[] unfoldable

/-- The head of a structure instance and of its fields' values, which
matching may unfold (the lift's `erase`, say). -/
def structFieldHeads (e : Lean.Expr) : MetaM (Array Name) := do
  let mut v ← whnfCore e
  if let some v' ← unfoldDefinition? v then v ← whnfCore v'
  return v.getAppArgs.foldl (fun acc a => acc ++ headConst a) (headConst e)

/-- Lift by `lift`: a definition of type `… → Lift L M`, whose parameters the
certificate is stated for. -/
def liftBy (name entry lift : Name) (helpers wrappers : Array Name) :
    Term.TermElabM Unit := do
  let ci ← getConstInfo lift
  unless ci.levelParams.isEmpty do throwError "lift: the lift `{lift}` is universe polymorphic"
  forallTelescopeReducing ci.type fun ps _ => do
    let some lv ← unfoldDefinition? (mkAppN (mkConst lift) ps) |
      throwError "lift: cannot unfold the lift `{lift}`"
    let lv ← whnfCore lv
    unless lv.isAppOf ``Lift.mk && lv.getAppNumArgs == 14 do
      throwError "lift: the lift `{lift}` must be a structure instance{indentExpr lv}"
    let as := lv.getAppArgs
    let l : Lang := { L := as[0]!, model := as[1]!, bases := ← registered lift .base
                      lift := mkAppN (mkConst lift) ps }
    let F := as[2]!
    let keyed ← (← registered lift .rule).mapM fun r => (ruleEntry r : MetaM _)
    let unfoldable := headConst l.L ++ headConst l.model ++ #[``Lift.simSpec] ++
      (← structFieldHeads l.lift)
    liftWith name entry helpers wrappers l F false ps #[] keyed unfoldable

syntax liftVia := &" via " ident
syntax liftUsing := " using " "[" ident,* "]"
syntax liftOps := &" ops " "[" ident,* "]"

/-- `lift_program foo := src [via ℓ] [using [helpers…]] [ops [wrappers…]]`
lifts `src` to an AST program `foo.ast`, with `foo.cert` its program
certificate against `src`: by the identity lift, or by the lift `ℓ` for all
of `ℓ`'s parameters. Helpers are listed callees first; the lists are
optional. -/
syntax (name := liftProgramCmd)
  "lift_program " ident " := " ident (liftVia)? (liftUsing)? (liftOps)? : command

def identsOf (stx : Option Syntax) : Term.TermElabM (Array Name) := do
  let some stx := stx | return #[]
  stx[2].getSepArgs.mapM fun i => realizeGlobalConstNoOverloadWithInfo i

elab_rules : command
  | `(lift_program $n := $e $[$v]? $[$u]? $[$o]?) => do
    let ns ← getCurrNamespace
    liftTermElabM do
      let entry ← realizeGlobalConstNoOverloadWithInfo e
      let helpers ← identsOf (u.map (·.raw))
      let wrappers ← identsOf (o.map (·.raw))
      match v with
      | some v =>
        let lift ← realizeGlobalConstNoOverloadWithInfo v.raw[1]
        liftBy (ns ++ n.getId) entry lift helpers wrappers
      | none => liftIdentity (ns ++ n.getId) entry helpers wrappers

end Freigen.Ast.Macro
