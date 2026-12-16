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
Helpers and the entry point take one argument. A helper may also be a pure definition `g`
(not a computation), of one argument or none (a constant): it is lifted as the computation
`fun y => pure (g y)`, whose certificate also states that its result is `g y`, and is
defined in the entry point's context. Its uses `g e` are ordinary calls against the source
as it is; the call's result is traced to `g e`, so the source's facts about `g e` hold.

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

Structures are lowered to the right-nested products of their data fields,
related by the packing `v = (a.x, a.y)`; proof fields (invariants) are dropped
(see the Structures section). Function certificates state the packing for
structure arguments and results; an entry point taking a structure is
certified on the inputs that pack one (`ProgramCertRel`), and one returning a
structure against the packing of its result.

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

/-- The representation of the source type `σ` in the lift: the one
constructor of the lift's representation type that represents `σ`. For an
object type, its AST type is the type's own, found first: unification
cannot solve `M.V ?t = σ` for `?t`. -/
def reflectRep (l : Lang) (σ : Lean.Expr) : MetaM Lean.Expr := do
  let obj ← isObjType l σ
  let t ← if obj then reflectData l σ
    else mkFreshExprMVar (← mkAppM ``Language.DataTp #[l.L])
  let repTy ← whnf (← l.rep t σ)
  let mut found := #[]
  if let some I := repTy.getAppFn.constName? then
    if let .inductInfo ii ← getConstInfo I then
      for ctor in ii.ctors do
        let saved ← saveState
        let c ← mkConstWithFreshMVarLevels ctor
        let (args, _, cty) ← forallMetaTelescopeReducing (← inferType c)
        -- Values of object types represent only object types (unifying them with
        -- another type unfolds `Tp.denote` at an unknown type).
        if !obj && isValType cty.appArg! then
          saved.restore
          continue
        if ← isDefEq cty repTy then
          let s ← instantiateMVars (mkAppN c args)
          unless s.hasExprMVar do found := found.push s
        saved.restore
  match found with
  | #[s] => return s
  | #[] =>
    if (σ.find? (·.isConstOf ``UInt32)).isSome then
      throwError "lift: `UInt32` is not supported yet; use `BitVec 32`{indentExpr σ}"
    throwError "lift: no representation of the source type{indentExpr σ}"
  | _ => throwError "lift: several representations of the source type{indentExpr σ}\n\
      {found.toList.map indentExpr}"

/-- The AST type a representation is indexed by. -/
def repData (l : Lang) (s : Lean.Expr) : MetaM Lean.Expr := do
  let t ← mkFreshExprMVar (← mkAppM ``Language.DataTp #[l.L])
  let σ ← mkFreshExprMVar (mkSort Level.one)
  unless ← isDefEq (← inferType s) (← l.rep t σ) do
    throwError "lift: internal error, not a representation{indentExpr s}"
  instantiateMVars t

/-- The elements of a vector literal `#v[x₁, …, xₖ]`, if `v` is one. -/
def vecLitElems? (v : Lean.Expr) : Option (Array Lean.Expr) := do
  guard (v.isAppOfArity ``Vector.mk 4)
  let arr := v.getArg! 2
  guard (arr.isAppOfArity ``List.toArray 2)
  let (_, xs) ← arr.appArg!.listLit?
  return xs.toArray

/-! ## Structures

A source structure whose fields are data is represented by the right-nested
product of its fields' representations (the field's own for one field). It is not an object type: its values are related to their AST
values by the packing relation `v = (a.f₁, (a.f₂, …))`, which the certificate
states. The source is never rewritten: an AST value standing for a structure
is bound to its packing (`y := (a.x, a.y)`), so that the structure's fields are
its projections definitionally, and the source's proofs about them hold as
they are. `reps` records which atom packs which source term; projections of a
known structure are read off its atom. Pairs of such types are represented the
same way. -/

/-- A structure type at its parameters: its constructor, applied to them, and
its fields with their types. -/
structure StructView where
  name : Name
  ctor : Lean.Expr
  numParams : Nat
  /-- All fields, and whether each is a proof. -/
  fields : Array Name
  proof : Array Bool

def StructView.dataFields (v : StructView) : Array Name :=
  (v.fields.zip v.proof).filterMap fun (f, p) => if p then none else some f

/-- Whether `S` is a user structure (not a class, not declared in Lean's own
libraries, whose structures such as `UInt32` are not data) or `Prod`. -/
def isUserStruct (S : Name) : CoreM Bool := do
  let env ← getEnv
  unless isStructure env S && !isClass env S do return false
  let some idx := env.getModuleIdxFor? S | return true
  return S == ``Prod || ![`Init, `Std, `Lean].contains env.header.moduleNames[idx.toNat]!.getRoot

/-- The view of `σ` if it is a user structure or a pair, not recursive. -/
def structView? (σ : Lean.Expr) : MetaM (Option StructView) := do
  let σ ← whnfR σ
  let .const S us := σ.getAppFn | return none
  unless ← isUserStruct S do return none
  let env ← getEnv
  let ctorVal ← getConstInfoCtor (getStructureCtor env S).name
  let params := σ.getAppArgs
  unless params.size == ctorVal.numParams do return none
  let ctor := mkAppN (mkConst ctorVal.name us) params
  let fields := getStructureFields env S
  -- Nested instances (`α × β × γ`) are not recursion.
  if (← getConstInfoInduct S).isRec then return none
  forallTelescope (← inferType ctor) fun xs _ => do
    unless xs.size == fields.size do return none
    let mut proof := #[]
    for x in xs do
      proof := proof.push (← isProp (← inferType x))
    return some { name := S, ctor, numParams := ctorVal.numParams, fields, proof }

/-- Reduce projections of constructor applications at the head, and in the
values projected. -/
partial def whnfStruct (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData.headBeta
  -- The `i`-th field of `s`, reduced, if it is a constructor application.
  let field (S : Name) (s : Lean.Expr) (i : Nat) : MetaM (Lean.Expr × Option Lean.Expr) := do
    let s ← whnfStruct s
    let env ← getEnv
    unless isStructure env S do return (s, none)
    let ctor := (getStructureCtor env S).name
    unless s.getAppFn.isConstOf ctor do return (s, none)
    let n := (← getConstInfoCtor ctor).numParams
    return (s, s.getAppArgs[n + i]?)
  if let .proj S i s := e then
    match ← field S s i with
    | (_, some a) => return ← whnfStruct a
    | (s, none) => return .proj S i s
  let some f := e.getAppFn.constName? | return e
  let some info ← getProjectionFnInfo? f | return e
  let as := e.getAppArgs
  unless as.size > info.numParams do return e
  let S := (← getConstInfoCtor info.ctorName).induct
  match ← field S as[info.numParams]! info.i with
  | (_, some a) => whnfStruct (mkAppN a as[info.numParams + 1:])
  | (s, none) => return mkAppN e.getAppFn (as.set! info.numParams s)

/-- The right-nested tuple of `xs`. -/
def mkTuple : List Lean.Expr → MetaM Lean.Expr
  | [] => return mkConst ``Unit.unit
  | [x] => return x
  | x :: xs => do mkAppM ``Prod.mk #[x, ← mkTuple xs]

/-- `(w.1, w.2) ↦ w`, bottom-up. -/
partial def collapse (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``Prod.mk 4 then
    let a := collapse (e.getArg! 2)
    let b := collapse (e.getArg! 3)
    let pr (n : Name) (i : Nat) (x : Lean.Expr) : Option Lean.Expr :=
      if x.isAppOfArity n 3 then some x.appArg!
      else if let .proj ``Prod j s := x then (if i == j then some s else none) else none
    match pr ``Prod.fst 0 a, pr ``Prod.snd 1 b with
    | some x, some y => if x == y then x else mkApp2 e.appFn!.appFn! a b
    | _, _ => mkApp2 e.appFn!.appFn! a b
  else e

/-- The first and the second component of a pair, reduced on a pair literal. -/
def fstOf (w : Lean.Expr) : MetaM Lean.Expr :=
  if w.isAppOfArity ``Prod.mk 4 then return w.getArg! 2 else mkAppM ``Prod.fst #[w]
def sndOf (w : Lean.Expr) : MetaM Lean.Expr :=
  if w.isAppOfArity ``Prod.mk 4 then return w.getArg! 3 else mkAppM ``Prod.snd #[w]

/-- The components of a right-nested tuple `w` of `n` values. -/
def components (w : Lean.Expr) : Nat → MetaM (List Lean.Expr)
  | 0 => return []
  | 1 => return [w]
  | n + 1 => return (← fstOf w) :: (← components (← sndOf w) n)

/-- The AST type of a structure: the product of its data fields' types, if each
is an object type, such a structure, or a type the lift represents, and none
depends on other fields (the AST has no dependent types; a field's source
type may: `Cert (Q w)` is `unit` whatever `w`). `none` for object types and
other types. -/
partial def packTp? (l : Lang) (σ : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if ← isObjType l σ then return none
  -- Arrays and vectors of structures, packed elementwise.
  let σw ← whnfR σ
  if σw.isAppOfArity ``Array 1 then
    return (← packTp? l σw.appArg!).map (mkApp (l.tpC ``Tp.array))
  if σw.isAppOfArity ``Vector 2 then
    return (← packTp? l (σw.getArg! 0)).map (mkApp2 (l.tpC ``Tp.vec) (σw.getArg! 1))
  let some v ← structView? σ | return none
  let ts? ← forallTelescope (← inferType v.ctor) fun xs _ => do
    let mut ts := #[]
    for x in xs, isProof in v.proof do
      if isProof then continue
      let t ← inferType x
      -- The lift's own representation first, as for any value (`CertW` is a structure).
      let tp? ← if ← isObjType l t then pure (some (← reflectTp l t))
        else match ← (try some <$> reflectRep l t catch _ => pure none) with
          | some r => pure (some (← whnf (← mkAppM ``Subtype.val #[← repData l r])))
          | none => packTp? l t
      let some tp := tp? | return none
      if xs.any (tp.containsFVar ·.fvarId!) then return none
      ts := ts.push tp
    return some ts
  let some ts := ts? | return none
  let rec tuple : List Lean.Expr → Lean.Expr
    | [] => l.tpC ``Tp.unit
    | [t] => t
    | t :: ts => mkApp2 (l.tpC ``Tp.prod) t (tuple ts)
  return some (tuple ts.toList)

/-- An object type, or the product representing a structure. -/
def reflectOrPack (l : Lang) (ty : Lean.Expr) : MetaM Lean.Expr := do
  if let some t ← packTp? l ty then return t
  reflectTp l ty

/-- The packing of the source value `a` of a structure type `σ`: the tuple of
its data fields, packed, read off a constructor application or projected
(`a.f`); fields of object types are themselves, and proofs are dropped. -/
partial def packTerm (l : Lang) (σ a : Lean.Expr) : MetaM Lean.Expr := do
  if ← isObjType l σ then return ← whnfStruct a
  let σw ← whnfR σ
  -- A vector literal is the literal of its elements' packings (as its builtin computes).
  if σw.isAppOfArity ``Vector 2 then
    if let some xs := vecLitElems? (← whnfStruct a) then
      let α := σw.getArg! 0
      let ps ← xs.mapM (packTerm l α)
      let β ← inferType ps[0]!
      let arr ← mkAppM ``List.toArray #[← mkListLit β ps.toList]
      return mkApp4 (mkConst ``Vector.mk [Level.zero]) β (σw.getArg! 1) arr
        (← mkEqRefl (σw.getArg! 1))
  if σw.isAppOfArity ``Array 1 || σw.isAppOfArity ``Vector 2 then
    let α := σw.getArg! 0
    let f ← withLocalDeclD `s α fun s => do mkLambdaFVars #[s] (← packTerm l α s)
    return ← mkAppM (if σw.isAppOfArity ``Array 1 then ``Array.map else ``Vector.map) #[f, a]
  let some v ← structView? σ | throwError "lift: internal error, not a structure{indentExpr σ}"
  let a' ← whnfStruct a
  let comps ← if a'.isAppOfArity v.ctor.getAppFn.constName! (v.numParams + v.fields.size) then
      pure <| (a'.getAppArgs[v.numParams:].toArray.zip v.proof).filterMap fun (c, p) =>
        if p then none else some c
    else v.dataFields.mapM (mkProjection a)
  mkTuple (← comps.toList.mapM fun c => do
    let t ← inferType c
    if ← isObjType l t then return ← packTerm l t c
    -- A value the lift represents, by its erasure (a `CertW` by its wire).
    match ← (try some <$> reflectRep l t catch _ => pure none) with
    | some r => repOf (← mkAppOptM ``Lift.erase #[none, none, l.lift, none, none, r, c])
    | none => packTerm l t c)

/-- The leaves of a packing: its components of object types. -/
partial def tupleLeaves (e : Lean.Expr) : Array Lean.Expr :=
  if e.isAppOfArity ``Prod.mk 4 then tupleLeaves (e.getArg! 2) ++ tupleLeaves (e.getArg! 3)
  else #[e]

/-- Explain why a structure type that is not packed cannot be. -/
def checkStruct (l : Lang) (σ : Lean.Expr) : MetaM Unit := do
  if ← isObjType l σ then return
  let σ ← whnfR σ
  let .const S _ := σ.getAppFn | return
  unless (← isUserStruct S) && (← packTp? l σ).isNone do return
  throwError "lift: the structure `{S}` cannot be represented as a product: its fields must \
    be proofs, or data (object types, such structures, or types the lift represents) whose \
    AST types depend on no other field{indentExpr σ}"

/-- The AST type of a structure type `σ` (see `packTp?`) that the lift does
not represent itself. -/
def structTp? (l : Lang) (σ : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some t ← packTp? l σ | return none
  try discard <| reflectRep l σ; return none catch _ => return some t

/-- How source values of type `σ` are represented: an object type `t` and a
relation `M.V t → σ → Prop`. Equality for object types; the graph of the
erasure for the lift's representations; the packing for structures. -/
def relFor (l : Lang) (σ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  if ← isObjType l σ then
    let t ← reflectTp l σ
    return (t, ← mkAppOptM ``Eq #[l.val t])
  if let some t ← structTp? l σ then
    let R ← withLocalDeclD `v (l.val t) fun v => withLocalDeclD `a σ fun a => do
      mkLambdaFVars #[v, a] (← mkEq v (← packTerm l σ a))
    return (t, R)
  let s ← try reflectRep l σ catch ex => do checkStruct l σ; throw ex
  let t ← whnf (← mkAppM ``Subtype.val #[← repData l s])
  let R ← withLocalDeclD `v (l.val t) fun v => withLocalDeclD `a σ fun a => do
    mkLambdaFVars #[v, a] (← mkEq v (← mkAppOptM ``Lift.erase #[none, none, l.lift, none, none, s, a]))
  return (t, R)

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
function of `y`, and the eraser, unfolded. -/
def eraserForDep (l : Lang) (τ σ : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let n := if let .lam n .. := σ then n else `y
  withLocalDeclD n τ fun y => do
    let s ← try reflectRep l (σ.beta #[y]) catch ex => do checkStruct l (σ.beta #[y]); throw ex
    let t ← repData l s
    if t.containsFVar y.fvarId! then
      throwError "lift: the AST type of{indentExpr (σ.beta #[y])}
depends on the argument"
    -- Over the source's own types, which matching need not unfold, and
    -- unfolded (`w.val`), so relations match the rules'.
    let eo ← withLocalDeclD `b (σ.beta #[y]) fun b => do
      mkLambdaFVars #[y, b] (← repOf (← mkAppOptM ``Lift.erase #[none, none, l.lift, none, none, s, b]))
    return (t, ← mkLambdaFVars #[y] s, eo)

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
  /-- A value that is a call (`g e`, for a definition `g` lifted as `fun y => pure (g y)`):
  certified by the call rule, with the rest of the source as its continuation. -/
  call : Bool := false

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

/-- The elements of a list of known length (`List.replicate 2 a`), by
reducing it a cell at a time. -/
partial def listElems? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    return (← listElems? e.appArg!).map (e.appFn!.appArg! :: ·)
  return none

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
    let res ← lambdaTelescope get fun ys body => argFn l xs fun _ subst =>
      return body.replaceFVars ys subst
    return { pattern := get, isValue := true, rule := ``ExprCert.vecGetNat
             args := [(`a, ← arg 0), (`n, ← arg 1), (`v, ← arg 2), (`i, ← arg 3),
               (`r, res)] : Entry }
  let setE ← lambdaTelescope set fun xs _ => do
    let arg (j : Nat) := argFn l xs fun ys _ => return ys[j]!
    let res ← lambdaTelescope set fun ys body => argFn l xs fun _ subst =>
      return body.replaceFVars ys subst
    return { pattern := set, isValue := true, rule := ``ExprCert.vecSetNat
             args := [(`a, ← arg 0), (`n, ← arg 1), (`v, ← arg 2), (`i, ← arg 3),
               (`x, ← arg 4), (`r, res)] : Entry }
  return #[getE, setE]

/-- The built-in entries for literals and builtins. Builtins and literal types
are written as functions of the language. -/
def staticEntries (l : Lang) : Term.TermElabM (Array Entry) :=
  return (← litsEntries l) ++ (← bvsEntries l) ++ (← checkedEntries l) ++ (← dataEntries l) ++
    (← vecNatEntries l)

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
           args := (`out, ← arg 1) :: common, tailArgs := common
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

/-- Uses of a definition `key` lifted as `fun y => pure (key y)` (or of a constant,
`fun _ => pure key`): values `key x`, certified as calls (`ExprCert.app`, or
`ExprCert.appLit` on `()` for a constant). -/
def valueCallEntry (l : Lang) (key src inp out αo Ro : Lean.Expr) (isConst : Bool) :
    MetaM Entry := do
  let common := [(`src, src), (`αo, αo), (`Ro, Ro), (`out, out)]
  if isConst then
    return { pattern := key, isValue := true, call := true, rule := ``ExprCert.appLit
             args := [(`tp, l.dataC ``DataTp.unit), (`c, mkConst ``Unit.unit),
               (`y, mkConst ``Unit.unit)] ++ common }
  let .forallE n τ _ _ ← whnfR (← inferType key) | throwError "lift: not a function{indentExpr key}"
  withLocalDeclD n τ fun x => do
    let xs := #[x]
    let const (v : Lean.Expr) := argFn l xs fun _ _ => return v
    return { pattern := ← mkLambdaFVars xs (mkApp key x), isValue := true, call := true
             rule := ``ExprCert.app
             args := (`inp, ← const inp) :: (`y, ← argFn l xs fun ys _ => return ys[0]!) ::
               (← common.mapM fun (n, v) => return (n, ← const v)) }


/-! ## Traversal state -/

/-- A function in scope, with its certificate at the current heap. -/
structure FnInfo where
  src : Lean.Expr
  cert : Lean.Expr
  /-- For a definition used as a value (`key e`): the definition at its parameters, and
  whether it is a constant. Its source is `fun y => pure (key y)`. -/
  value : Option (Lean.Expr × Bool) := none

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
  /-- Source terms of structures (and AST terms bound for packings) with an atom whose
  value is, definitionally, their packing. -/
  reps : Array (Lean.Expr × Lean.Expr) := #[]
  /-- Set while binding a value only the AST needs (a packing): the binding is recorded
  in `reps`, and the source is left as it is. -/
  astOnly : Bool := false
  /-- The heads of the source types the lift represents itself (`CertW`): never packed. -/
  repHeads : Array Name := #[]
  fns : Array FnInfo := #[]
  /-- Entries, by head symbol. -/
  table : Std.HashMap Name (Array Entry)
  /-- Operation wrappers, unfolded to raw operations. -/
  wrappers : Array Name
  /-- The entry point's assumptions (`[Prime]`): parameters that are propositions the
  language's parameters do not determine, which the certificate is stated under. -/
  assumptions : Array Lean.Expr := #[]
  /-- Definitions matching may unfold besides reducible ones and instances: the
  language and the lift, with their auxiliary definitions. -/
  unfoldable : Array Name
  /-- Whether the lift is the identity, over the language's own operations. -/
  identity : Bool
  /-- How source types are represented, by type: whether it is an object type
  (`isObj`), the packing of a structure (`structTpOf?`), the lift's representation
  (`liftRepOf?`). Each is decided by trying to elaborate a representation, which is
  costly on large structures, and asked on every `let`, operand and rule argument; the
  answers depend only on the type. -/
  typeCache : IO.Ref (Std.HashMap (Nat × Lean.Expr) (Option Lean.Expr))

abbrev M := ReaderT Ctx MetaM

/-- `k σ`, cached by the type `σ` (without metavariables) under `tag`. -/
def cachedByType (tag : Nat) (σ : Lean.Expr) (k : M (Option Lean.Expr)) : M (Option Lean.Expr) := do
  if σ.hasMVar then return ← k
  let ref := (← read).typeCache
  if let some r := (← ref.get)[(tag, σ)]? then return r
  let r ← k
  ref.modify (·.insert (tag, σ) r)
  return r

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

/-- `isObjType`, cached by type. -/
def isObjTypeM (ty : Lean.Expr) : M Bool := do
  let ty ← instantiateMVars ty
  return (← cachedByType 0 ty do
    return if ← isObjType (← read).lang ty then some (mkConst ``True) else none).isSome

/-- Whether source values of type `ty` are AST values themselves. -/
def isObj (ty : Lean.Expr) : M Bool := do
  return isValType ty || (← isObjTypeM ty)

/-- The type of `v`, if it is a structure represented by its packing. -/
def structTpOf? (v : Lean.Expr) : M (Option Lean.Expr) := do
  let σ ← instantiateMVars (← inferType v)
  -- Cheap tests first: this runs on every `let`, operand and rule argument.
  if isValType σ then return none
  let σ ← whnfR σ
  let .const S _ := σ.getAppFn | return none
  let repHeads := (← read).repHeads
  if repHeads.contains S then return none
  unless (← isUserStruct S) || S == ``Array || S == ``Vector do return none
  -- Pairs, arrays and vectors only hold structures if one occurs in their type.
  if S == ``Prod || S == ``Array || S == ``Vector then
    let env ← getEnv
    let user := σ.foldConsts false fun c acc => acc || (c != ``Prod && !repHeads.contains c &&
      isStructure env c && !isClass env c &&
      match env.getModuleIdxFor? c with
      | some idx => ![`Init, `Std, `Lean].contains env.header.moduleNames[idx.toNat]!.getRoot
      | none => true)
    unless user do return none
  if ← isObj σ then return none
  cachedByType 1 σ (structTp? (← read).lang σ)

/-- The structure and field a projection `s.f` reads. -/
def projOf? (t : Lean.Expr) : MetaM (Option (Lean.Expr × Name)) := do
  if let .proj S i s := t then return some (s, (getStructureFields (← getEnv) S)[i]!)
  let some f := t.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? f | return none
  unless t.getAppNumArgs == info.numParams + 1 do return none
  let S := (← getConstInfoCtor info.ctorName).induct
  return some (t.appArg!, (getStructureFields (← getEnv) S)[info.i]!)

/-- The atom recorded in `reps` for the term `t`: syntactically, or up to how its
types are spelled (`BitVec 32` or `M.V (.int 32)`). -/
def findRep? (t : Lean.Expr) : M (Option Lean.Expr) := do
  let reps := (← read).reps
  if let some (_, y) := reps.find? (·.1 == t) then return some y
  -- All unit values are `()`, by eta, however they are written.
  let isUnit (e : Lean.Expr) := e.isConstOf ``Unit.unit || e.isAppOfArity ``PUnit.unit 0 ||
    e.isConstOf ``PUnit.unit
  if isUnit t then
    if let some (_, y) := reps.find? (isUnit ·.1) then return some y
  -- Pairs and projections by their components: their types follow, however spelled
  -- (`ctx.W` or `(model P).V (.base .wire)`).
  let comps (e : Lean.Expr) : Option (Array Lean.Expr) :=
    if e.isAppOfArity ``Prod.mk 4 then some #[e.getArg! 2, e.getArg! 3]
    else if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then some #[e.appArg!]
    else none
  for (k, y) in reps.reverse do
    unless k.getAppFn.constName? == t.getAppFn.constName? && k.getAppNumArgs == t.getAppNumArgs do
      continue
    if let (some ck, some ct) := (comps k, comps t) then
      if ck == ct then return some y
      continue
    if ← withNewMCtxDepth (withReducible (isDefEq k t)) then return some y
  return none

/-- The AST term `P` with every pair and projection in it that has an atom
replaced by the atom, bottom-up. -/
partial def lookupRep (P : Lean.Expr) : M Lean.Expr := do
  let P := collapse P
  let P ← if P.isAppOfArity ``Prod.mk 4 then
      pure <| collapse (mkApp2 P.appFn!.appFn! (← lookupRep (P.getArg! 2)) (← lookupRep (P.getArg! 3)))
    else if P.isAppOfArity ``Prod.fst 3 || P.isAppOfArity ``Prod.snd 3 then
      pure <| mkApp P.appFn! (← lookupRep P.appArg!)
    else pure P
  return (← findRep? P).getD P

/-- The lift's representation of the value `s`, if it has one and something
packed (a structure's field) may be it. -/
def liftRepOf? (s : Lean.Expr) : M (Option Lean.Expr) := do
  if (← read).reps.isEmpty then return none
  let σ ← instantiateMVars (← inferType s)
  if (← isProp σ) || (← isObj σ) then return none
  cachedByType 2 σ do try some <$> reflectRep (← read).lang σ catch _ => pure none

mutual
/-- `t` is the erasure (`s.val`) of the value `s` the lift represents: `s`'s AST term. -/
partial def erasureOf? (t s : Lean.Expr) : M (Option Lean.Expr) := do
  let some r ← liftRepOf? s | return none
  let e ← repOf (← mkAppOptM ``Lift.erase #[none, none, (← read).lang.lift, none, none, r, s])
  unless e == t do return none
  astOf s

/-- The AST term (an atom, or a tuple or projections of atoms) whose value is,
definitionally, the packing of the source term `t`: for a structure known
through `reps`, a field of one, or a constructor application of such terms. -/
partial def astOf (t : Lean.Expr) : M (Option Lean.Expr) := do
  let t := (← instantiateMVars t).consumeMData
  if ← isAtom t then return t
  if let some y ← findRep? t then return y
  let t' ← whnfStruct t
  if t' != t then return ← astOf t'
  let l := (← read).lang
  if let some (s, f) ← projOf? t then
    let some _ ← structTpOf? s | return ← erasureOf? t s
    let some v ← structView? (← inferType s) | return none
    let some j := v.dataFields.idxOf? f | return none
    let some P ← astOf s | return none
    return some (← lookupRep (← components P v.dataFields.size)[j]!)
  let σ ← instantiateMVars (← inferType t)
  let some _ ← structTpOf? t | return none
  let some v ← structView? σ | return none
  unless t.isAppOfArity v.ctor.getAppFn.constName! (v.numParams + v.fields.size) do return none
  let mut cs := #[]
  for c in t.getAppArgs[v.numParams:].toArray, isProof in v.proof do
    if isProof then continue
    let some P ← astOf c | return none
    cs := cs.push P
  discard <| pure l
  lookupRep (← mkTuple cs.toList)
end

/-- Whether `e` is built from atoms by pairs and projections: an AST value
to bind, not a source term. -/
partial def isAstTerm (e : Lean.Expr) : M Bool := do
  if ← isAtom e then return true
  if e.isAppOfArity ``Prod.mk 4 then
    return (← isAstTerm (e.getArg! 2)) && (← isAstTerm (e.getArg! 3))
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then return ← isAstTerm e.appArg!
  return e.isConstOf ``Unit.unit || e.isAppOfArity ``PUnit.unit 0

/-- A packing (a tuple of source terms), with every term known through `reps`
replaced by its AST term, collapsed, and with a proof that they are equal where
that is not by definition: a ghost's erasure (`w.val`, for a `CertW` an
operation returned) is its representative by the ghost's proof only. -/
partial def normPackP (e : Lean.Expr) : M (Lean.Expr × Option Lean.Expr) := do
  let e ← whnfStruct e
  if e.isAppOfArity ``Prod.mk 4 then
    let (a, pa) ← normPackP (e.getArg! 2)
    let (b, pb) ← normPackP (e.getArg! 3)
    let pair := e.appFn!.appFn!
    let pf ← if pa.isNone && pb.isNone then pure none else
      let pa ← match pa with | some p => pure p | none => mkEqRefl a
      let pb ← match pb with | some p => pure p | none => mkEqRefl b
      pure (some (← mkAppM ``congr #[← mkAppM ``congrArg #[pair, pa], pb]))
    return (← lookupRep (mkApp2 pair a b), pf)
  if let some P ← astOf e then return (P, none)
  -- The packing of an array or vector (`xs.map f`) is the atom packing `xs`.
  if e.isAppOfArity ``Array.map 4 || e.isAppOfArity ``Vector.map 5 then
    if let some P ← astOf e.appArg! then
      -- A literal's atom is the literal of the packings: `vector_map_lit` relates them.
      if e.isAppOfArity ``Vector.map 5 then
        let T ← whnfStruct e.appArg!
        if T.isAppOfArity ``Vector.mk 4 && (vecLitElems? T).isSome then
          let l := (T.getArg! 2).appArg!
          let pf ← mkAppOptM ``vector_map_lit #[none, none, none, e.getArg! 3, l, T.getArg! 3]
          return (P, some (← mkEqSymm pf))
      return (P, none)
  if let some (s, _) ← projOf? e then
    if let some g := (← read).ghosts.find? (·.var == s) then
      let fty ← whnf (← inferType g.proof)
      if fty.isAppOfArity ``Eq 3 && (← repOf fty.appArg!) == e then return (g.rep, some g.proof)
  return (e, none)

/-- `normPackP` without the proof. -/
def normPack (e : Lean.Expr) : M Lean.Expr := return (← normPackP e).1

/-- Move to a larger heap: every function certificate is moved along. -/
def withHeap (h' hle : Lean.Expr) (k : M α) : M α := do
  let fns ← (← read).fns.mapM fun i => do
    let cert ← mkRule ``FnCert.mono [(`hf, i.cert), (`h', h'), (`hle, hle)]
    return { i with cert }
  withReader (fun c => { c with heap := h', fns }) k

def entriesFor (f : Lean.Expr) : M (Array Entry) := do
  let c ← read
  let calls ← c.fns.filterMapM fun i => do
    if let some (key, isConst) := i.value then
      unless key.getAppFn == f do return none
      let as := (← instantiateMVars (← inferType i.cert)).getAppArgs
      return some (← valueCallEntry c.lang key i.src as[8]! as[9]! as[11]! as[15]! isConst)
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

/-- The structure value, read by the projections of `t`, that no atom packs: the
innermost one. -/
partial def structRoot? (t : Lean.Expr) : M (Option Lean.Expr) := do
  let some (s, _) ← projOf? (← whnfStruct t) | return none
  let some _ ← structTpOf? s | return none
  if (← astOf s).isSome then return none
  return (← structRoot? s).getD s

/-- For a structure value that no atom packs yet: what to bind first. A
source term among its fields (`true`: bind in the source), or else the AST
tuple of its packing (`false`: bind for the AST only). -/
def packBind? (v : Lean.Expr) : M (Option (Lean.Expr × Bool)) := do
  let some _ ← structTpOf? v |
    -- A value the lift represents, read off a packed structure (`a.w`): its AST term.
    let some r ← liftRepOf? v | return none
    let N ← normPack (← repOf (← mkAppOptM ``Lift.erase #[none, none, (← read).lang.lift, none, none, r, v]))
    if (← isAtom N) || !(← isAstTerm N) then return none
    return some (N, false)
  let l := (← read).lang
  if let some P ← astOf v then
    if ← isAtom P then return none
  let N ← normPack (← packTerm l (← instantiateMVars (← inferType v)) v)
  if ← isAtom N then return none
  -- A structure nothing packs (a call's result) is bound itself, as it is in the source.
  -- A structure's constructor application is packed by its fields; any other value with an
  -- entry (a call, an array or vector builtin, a vector literal) is bound as it is.
  let byFields := (← isConstructorApp v) && (← structView? (← inferType v)).isSome
  if (← astOf v).isNone && !byFields && ((vecLitElems? v).isSome ||
      !((← entriesFor v.getAppFn).filter (·.isValue)).isEmpty) then
    return some (v, true)
  for leaf in tupleLeaves N do
    unless ← isAstTerm leaf do
      return some ((← structRoot? leaf).getD leaf, true)
  return some (N, false)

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

/-- A premise `v = pack y` between an atom `v` and a structure variable `y`
not yet represented: `v`, `y` and the packing. -/
def substPack (d : Lean.Expr) (pending : Array Lean.Expr) :
    M (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let d ← whnfR d
  unless d.isAppOfArity ``Eq 3 do return none
  let v := d.appFn!.appArg!.consumeMData
  unless v.isFVar && (← isAtom v) do return none
  let l := (← read).lang
  for y in pending do
    let some _ ← structTpOf? y | continue
    let σ ← inferType y
    let packed ← packTerm l σ y
    unless ← isDefEq d.appArg! packed do continue
    return some (v, y, packed)
  return none

/-- A premise `a = t` of the current rule, between a source variable `a` it binds and a
source term `t`. -/
def substSrc (d : Lean.Expr) (fresh : Array Lean.Expr) : M (Option (Lean.Expr × Lean.Expr)) := do
  let d ← whnfR d
  unless d.isAppOfArity ``Eq 3 do return none
  let a := d.appFn!.appArg!.consumeMData
  let t := d.appArg!.consumeMData
  unless a.isFVar && fresh.contains a && !t.isFVar && !t.containsFVar a.fvarId! do return none
  if isValType (← inferType a) then return none
  return some (a, t)

/-- A premise `v = t` of the current rule, between an AST variable `v` it binds and a
source term `t` of an object type that is no other binder's (a call's value): `v`, `t`
and `t` as its own packing. -/
def substVal (d : Lean.Expr) (pending fresh : Array Lean.Expr) :
    M (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let d ← whnfR d
  unless d.isAppOfArity ``Eq 3 do return none
  let v := d.appFn!.appArg!.consumeMData
  let t := d.appArg!.consumeMData
  unless v.isFVar && fresh.contains v && (← isAtom v) && !t.isFVar do return none
  unless isValType (← inferType v) do return none
  if t.containsFVar v.fvarId! || pending.any (fun g => g.isFVar && t.containsFVar g.fvarId!) then
    return none
  unless ← isObj (← inferType t) do return none
  return some (v, t, t)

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
  -- The source value represented: what a ghost or hypothesis must be about.
  let rhs := goal.appArg!
  let isProjApp ← match rhs.getAppFn.constName? with
    | some f => pure (← getProjectionFnInfo? f).isSome
    | none => pure false
  let y := if rhs.isAppOf ``Lift.erase || isProjApp then rhs.appArg! else rhs
  for g in c.ghosts do
    if g.var == y then
      if ← isDefEq goal (← inferType g.proof) then return .ok g.proof
  -- A term about a ghost (`o.isSome`) that its proof relates to an atom, but that was not
  -- replaced in the source (it occurs in a type there, as in `o.get h`).
  for g in c.ghosts do
    if (y.find? (· == g.var)).isSome then
      let saved ← (saveState : MetaM Meta.SavedState)
      if ← isDefEq goal (← inferType g.proof) then return .ok g.proof
      (saved.restore : MetaM Unit)
  if y.isFVar then
    for h in c.hyps do
      let hty ← inferType h
      if hty.containsFVar y.fvarId! then
        if ← isDefEq hty goal then return .ok h
  let goal ← whnfR goal
  if goal.isAppOfArity ``Eq 3 then
    let xm := goal.appFn!.appArg!
    -- A packing, or a term known through `reps`, is its atom.
    let (r, pf?) ← normPackP (← repOf goal.appArg!)
    if ← isAtom r then
      if ← isDefEq xm r then return .ok (← match pf? with | some p => pure p | none => mkEqRefl r)
    else if !r.hasFVar then
      -- A closed value (`()`): any atom equal to it represents it.
      for a in c.atoms.reverse do
        let saved ← (saveState : MetaM Meta.SavedState)
        if (← isDefEq a r) && (← isDefEq xm a) then return .ok (← mkEqRefl a)
        (saved.restore : MetaM Unit)
    else if !(← (c.ghosts.map (·.var)).anyM fun g => return r.containsFVar g.fvarId!) then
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
      ``Builtin.denote_vecSet, ``Builtin.denote_arith, ``Builtin.denote_arrGet_map,
      ``Builtin.denote_arrSet_map, ``Builtin.denote_arrPush_map, ``Builtin.denote_arrLen_map,
      ``Builtin.denote_arrEmpty_map, ``Builtin.denote_vecGet_map, ``Builtin.denote_vecSet_map] do
    let saved ← saveState
    let c ← mkConstWithFreshMVarLevels n
    let (args, _, concl) ← forallMetaTelescopeReducing (← inferType c)
    -- The arguments first (they determine a packing's `f`), or else the result first (it
    -- determines what a packed operand hides: `x` in `f x`).
    let unify : MetaM Bool := withConfig (fun c => { c with zetaDelta := true }) do
      let saved ← saveState
      if ← isDefEq concl ty then return true
      saved.restore
      -- The builtin (and so the AST types) before the result, whose packing function's
      -- type `β → M.V a` only unifies once `a` is known.
      let lc := concl.appFn!.appArg!
      let lt := ty.appFn!.appArg!
      if lc.isAppOfArity ``Builtin.denote 6 && lt.isAppOfArity ``Builtin.denote 6 then
        unless (← isDefEq (lc.getArg! 1) (lt.getArg! 1)) && (← isDefEq (lc.getArg! 4) (lt.getArg! 4)) do
          return false
        -- Then each argument that unifies on its own (an index), skipping the others.
        let mut ac := lc.getArg! 5
        let mut aT := lt.getArg! 5
        while ac.isAppOf ``HList.cons && aT.isAppOf ``HList.cons do
          let n := ac.getAppNumArgs
          let s ← saveState
          unless ← isDefEq (ac.getArg! (n - 2)) (aT.getArg! (aT.getAppNumArgs - 2)) do s.restore
          ac := ac.appArg!
          aT := aT.appArg!
      pure ((← isDefEq concl.appArg! ty.appArg!) && (← isDefEq concl ty))
    if ← unify then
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

mutual

/-- Certify the computation `s` in context `γ`, returning object type `o`,
with results related by `R`. -/
partial def trComp (s γ o R : Lean.Expr) : M Lean.Expr := do
  let s := (← instantiateMVars s).consumeMData.headBeta
  if let .letE n ty v b nd := s then
    if v.isLambda && (← isFree (← inferType (← etaExpand v)).getForallBody) then
      return ← trJoin n ty v b s γ o R
    let obj ← isObj ty
    -- A structure is substituted once its fields are atoms, so they are
    -- computed once and its projections cost nothing.
    if !obj then if let some _ ← structTpOf? v then
      let l := (← read).lang
      let T ← normPack (← packTerm l ty v)
      for leaf in tupleLeaves T do
        if (← isAstTerm leaf) || !(v.find? (· == leaf)).isSome then continue
        return ← bindValue leaf (fun y => .letE n ty (v.replace fun e => if e == leaf then some y else none) b nd) γ o R
      return ← trComp (b.instantiate1 v) γ o R
    -- Atoms, and values that are not AST values (proofs), are substituted.
    if (← isAtom v) || !obj then
      return ← trComp (b.instantiate1 v) γ o R
    -- The `let` stays until its value is a variable, so the value is bound once
    -- even when its own operands must be bound first.
    return ← bindValue v (fun v' => .letE n ty v' b nd) γ o R
  let f := s.getAppFn
  let as := s.getAppArgs
  if f.isConstOf ``Pure.pure && as.size == 4 then
    let v := as[3]!
    if v.isAppOfArity ``ForInStep.yield 2 || v.isAppOfArity ``ForInStep.done 2 then
      return ← trStep v (fun v' => mkAppN f (as.set! 3 v')) γ o R
    let obj ← isObj (← inferType v)
    if obj && !(← isAtom v) then return ← bindValue v (mkAppN f <| as.set! 3 ·) γ o R
    if !obj then
      if let some (t, inSrc) ← packBind? v then
        if !inSrc then return ← bindAst t s γ o R
        return ← bindValue t (fun y => mkAppN f <| as.set! 3 (v.replace fun e => if e == t then some y else none)) γ o R
    let r ← RuleInst.new ``ExprCert.ret
    setBase r γ o R
    r.set `a v
    concludeIn r γ o R
    -- A relation that is not an equation (a postcondition `a = g y ∧ …`) is left to
    -- `discharge`, which splits it.
    let hRty ← instantiateMVars (← inferType (← r.arg `hR))
    if !obj && (← whnfR hRty).isAppOfArity ``Eq 3 then
      match ← represent hRty with
      | .ok p => r.set `hR p
      | .error t =>
        let swap (y : Lean.Expr) := mkAppN f <| as.set! 3 (v.replace fun e => if e == t then some y else none)
        return ← bindValue t swap γ o R
    discharge r
    return ← r.finish
  if f.isConstOf ``Bind.bind && as.size == 6 then
    let x := as[4]!.consumeMData.headBeta
    -- Monadic padding: binding a return is definitionally its continuation.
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
  if (← isObj (← inferType a)) && !(← isAtom a) then return ← bindValue a withA γ o R
  if let some (t, inSrc) ← packBind? a then
    if !inSrc then return ← bindAst t (rebuild v) γ o R
    return ← bindValue t (fun y => withA (a.replace fun e => if e == t then some y else none)) γ o R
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
  -- A field of a structure: of one built in the source, or one with an atom packing it.
  let v' ← match ← (if (← read).reps.isEmpty then pure none else astOf v) with
    | some P => pure P
    | none => whnfStruct v
  if v' != v then
    if ← isAtom v' then return ← trComp (rebuild v') γ o R
    return ← bindValue v' rebuild γ o R
  -- A field of a structure nothing packs yet (a call's result): the structure first, as
  -- a value the rest of the source then uses.
  if let some root ← structRoot? v then
    let v ← whnfStruct v
    let swap (r : Lean.Expr) := rebuild (v.replace fun e => if e == root then some r else none)
    for e in (← entriesFor root.getAppFn).filter (·.isValue) do
      if let some p ← applyEntry e root swap none γ o R then return p
  let mut entries := (← entriesFor v.getAppFn).filter (·.isValue)
  if let some xs := vecLitElems? v then
    entries := entries.push (← vecLitEntry (← read).lang xs.size)
  for e in entries do
    if let some p ← applyEntry e v rebuild none γ o R then return p
  noMatch entries v
  unsupported "value" v

/-- Bind the AST term `t` (a packing) for the AST only, recording it in `reps`, and
continue with the source `src` unchanged. -/
partial def bindAst (t src : Lean.Expr) (γ o R : Lean.Expr) : M Lean.Expr := do
  -- Every part already bound is its atom: the source is not rebuilt, so a binding
  -- must make progress through `reps`.
  let t ← lookupRep t
  withReader (fun c => { c with astOnly := true }) (bindValue t (fun _ => src) γ o R)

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
    if ← isObjTypeM ty then
      unless ← isAtom vals[i]! do
        let swap (y : Lean.Expr) := rebuild (e.pattern.beta (vals.set! i y))
        return some (← bindValue vals[i]! swap γ o R)
    else if let some (t, inSrc) ← packBind? vals[i]! then
      if !inSrc then return some (← bindAst t (rebuild x) γ o R)
      let swap (y : Lean.Expr) := rebuild (e.pattern.beta
        (vals.set! i (vals[i]!.replace fun e => if e == t then some y else none)))
      return some (← bindValue t swap γ o R)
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
    if (← inferType v).isType && used[i]! then reflectOrPack (← read).lang v else pure v
  -- Packed operands (structures, arrays of them) are their atoms, and a packed result is
  -- the packing of the source's: the builtin computes on packings.
  let packedOp ← vals.mapM fun v => do
    if (← inferType v).isType then return false
    return (← structTpOf? v).isSome
  let builtinRule := [``ExprCert.builtin, ``ExprCert.vecGetNat, ``ExprCert.vecSetNat].contains rule
  let packedRes := builtinRule && (← structTpOf? x).isSome
  let packed := builtinRule && (packedRes || packedOp.any id)
  let argVals ← if !packed then pure argVals else
    argVals.mapIdxM fun i v => do
      if !packedOp[i]! then return v
      let P ← match ← astOf v with
        | some P => pure P
        | none => normPack (← packTerm (← read).lang (← instantiateMVars (← inferType v)) v)
      unless ← isAtom P do throwError "lift: internal error, no atom packs{indentExpr v}"
      return P
  for (n, f) in args do
    if packed && n == `r then continue
    r.set n (f.beta argVals)
    r.synthInstances
  if packed then
    r.set `r (← if packedRes then packTerm (← read).lang (← instantiateMVars (← inferType x)) x
      else pure x)
  if e.call then
    -- The rest of the source, as it is: `pure (g e) >>= fun _ => rest` is `rest`.
    let .forallE n d _ _ ← whnfR (← instantiateMVars (← inferType (← r.arg `tk))) |
      throwError "lift: internal error, `{rule}` has no continuation"
    r.set `tk (← withLocalDeclD n d fun a => mkLambdaFVars #[a] (rebuild x))
  else if e.isValue then r.set `t (rebuild x)
  concludeIn r γ o R
  -- The conclusion's source must be the source.
  let .app _ src := r.concl | unreachable!
  unless ← matchDefEq src (rebuild x) do
    throwError "lift: `{rule}` does not match the source{indentExpr (rebuild x)}"
  setRels r
  -- A packed result is recorded for the source value, which stays in the source.
  if packedRes then
    return some (← withReader (fun c => { c with astOnly := true })
      (bindLet r x (fun _ => rebuild x) γ o R (val := some (← instantiateMVars (← r.arg `r)))))
  if e.isValue && !e.call then return some (← bindLet r x rebuild γ o R)
  discharge r
  return some (← r.finish)

/-- Bind the value `x` of a builtin, literal or value rule by a `let`, so that the
source's proofs about it (an array's size) stay valid, and certify the rest
at it: its premise `hk` is proved under the `let`. -/
partial def bindLet (r : RuleInst) (x : Lean.Expr) (rebuild : Lean.Expr → Lean.Expr)
    (γ o R : Lean.Expr) (val : Option Lean.Expr := none) : M Lean.Expr := do
  discharge r (skip := #[`hk])
  let k ← r.arg `k
  let .forallE kn dom _ _ ← whnfR (← instantiateMVars (← inferType k)) |
    throwError "lift: internal error, `{r.name}` has no continuation"
  -- Named after the source's `let`, if the value is one.
  let n := if let .letE n .. := rebuild x then n else `x
  -- The AST's value: the source's, or its packing for a packed result (`val`).
  let v := val.getD x
  withLetDecl n (← inferType v) v fun y => do
    let reg := (← read).astOnly
    let reps0 := (← read).reps
    let reps := if reg then reps0.push (x.consumeMData, y) else reps0
    let p ← withReader (fun c => { c with astOnly := false, reps })
      (withAtom y (trComp (rebuild y) γ o R))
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
condition is computed by the builtin that decides `p`, or is `b` itself for
`p := b = true`, and each branch is certified under its side of `p`. -/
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
      if (← isObjTypeM (← inferType m)) && !(← isAtom v) &&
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
      if (← isObjTypeM ty) && !(← isAtom vals[i]!) then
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
  -- A boolean (`if h : b then`, `p := b = true`): no builtin, the AST branches on the
  -- atom representing `b`, so the source keeps `b` and its proofs about it.
  if let some (_, b, tru) := as[1]!.eq? then
    if tru.isConstOf ``Bool.true then
      let cv ← mkFreshExprMVar (mkConst ``Bool)
      let hc ← match ← represent (← mkEq cv b) with
        | .ok hc => pure hc
        | .error t =>
          let swap (y : Lean.Expr) := rebuild (x.replace fun e => if e == t then some y else none)
          return ← bindValue t swap γ o R
      let r ← RuleInst.new (if cont.isSome then ``ExprCert.dite_bool else ``ExprCert.dite_bool_tail)
      setBase r γ o R
      r.set `c (← instantiateMVars cv)
      r.set `b b
      r.set `hc hc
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
  -- to a variable. So is the result type: a tail rule may state it through an
  -- index of the source (a hint's shape, `sh.tp`), which only the source fixes.
  let fixed := #[(0, l.L), (1, l.model), (2, c.Γ'), (3, c.F), (5, c.sim), (6, γ), (7, γ),
    (10, c.heap)]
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
  unless ← isDefEq as[8]! o do return none
  unless ← isDefEq as[12]! R do return none
  -- Operands that are not variables are bound first.
  for (_, m, _) in r.args do
    let v ← instantiateMVars m
    if v.hasExprMVar then continue
    if ← isObjTypeM (← inferType m) then
      unless ← isAtom v do
        unless (x.find? (· == v)).isSome do
          throwError "lift: cannot bind the operand{indentExpr v}\nof `{rule}`"
        let swap (y : Lean.Expr) := rebuild (x.replace fun t => if t == v then some y else none)
        return some (← bindValue v swap γ o R)
    else if let some (t, inSrc) ← packBind? v then
      if !inSrc then return some (← bindAst t (rebuild x) γ o R)
      unless (x.find? (· == t)).isSome do
        throwError "lift: cannot bind{indentExpr t}\nfor the operand{indentExpr v}\nof `{rule}`"
      let swap (y : Lean.Expr) := rebuild (x.replace fun e => if e == t then some y else none)
      return some (← bindValue t swap γ o R)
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
    (pending : Array Lean.Expr := #[]) (rename : Name → Option Name := fun _ => none)
    (fresh : Array Lean.Expr := #[]) : M Lean.Expr := do
  match ty with
  | .forallE n d b _ =>
    if ← isEmptyType d then
      return ← absurdLam n d fun x => return b.instantiate1 x
    let n := (rename n).getD ((sourceBinder b).getD n)
    withLocalDeclD n d fun x => do
      let rest := b.instantiate1 x
      let fresh := fresh.push x
      if ← isProp d then
        -- A conjunction is its conjuncts, in order.
        let dw ← whnfR d
        if dw.isAppOfArity ``And 2 && !rest.containsFVar x.fvarId! then
          let (p, q) := (dw.appFn!.appArg!, dw.appArg!)
          let split := Lean.mkForall `h .default p (Lean.mkForall `h .default q rest)
          let P ← premise split unfold pending rename fresh
          return ← mkLambdaFVars #[x]
            (mkApp2 P (mkApp3 (mkConst ``And.left) p q x) (mkApp3 (mkConst ``And.right) p q x))
        if let some (v, y) ← substEq d then
          let p ← premise (rest.replaceFVar y v) unfold (pending.erase y) rename fresh
          let motive ← mkLambdaFVars #[y] rest
          return ← mkLambdaFVars #[x] (← mkNdrec v y motive p x)
        -- A source variable equal to a source term (a call's result, `a = g e`) is that
        -- term: substituting a variable keeps the rest well-typed.
        if let some (a, t) ← substSrc d fresh then
          let p ← premise (rest.replaceFVar a t) unfold
            (pending.map fun e => e.replaceFVar a t) rename fresh
          let α ← inferType a
          let hsym := mkApp4 (mkConst ``Eq.symm [← getLevel α]) α a t x
          return ← mkLambdaFVars #[x] (← mkNdrec t a (← mkLambdaFVars #[a] rest) p hsym)
        -- An AST variable equal to the packing of a source term (a structure, or a call's
        -- value) is bound to it.
        let rep? ← match ← substPack d pending with
          | some r => pure (some r)
          | none => substVal d pending fresh
        if let some (v, a, packed) := rep? then
          return ← mkLambdaFVars #[x] (← bindRepAt v a packed x rest unfold pending rename fresh)
        let p ← withReader (fun c => { c with hyps := c.hyps.push x })
          (premise rest unfold pending rename fresh)
        return ← mkLambdaFVars #[x] p
      if ← isObj d then
        return ← mkLambdaFVars #[x] (← withAtom x (premise rest unfold pending rename fresh))
      mkLambdaFVars #[x] (← premise rest unfold (pending.push x) rename fresh)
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
            -- Not where the term occurs in a type that needs it as it is (`o.get h`, for
            -- `h : o.isSome = true`): the source keeps it, known through the ghost.
            if ← isTypeCorrect motive then
              let q ← premise (body.instantiate1 lhs) unfold pending[1:] rename
              return ← mkNdrec lhs rhs motive q p
      premise ty unfold pending[1:] rename

/-- Certify `rest` (under the hypothesis `hv : v = packed`, `packed` the packing of the
source term `a`) with the AST variable `v` bound to `packed`: `a`'s fields are then the
atom's projections definitionally, so the source's proofs about them hold as they are. -/
partial def bindRepAt (v a packed hv rest : Lean.Expr) (unfold : Lean.Expr → Lean.Expr)
    (pending : Array Lean.Expr) (rename : Name → Option Name) (fresh : Array Lean.Expr) :
    M Lean.Expr := do
  let p ← withLetDecl `y (← inferType v) packed fun y => do
    let rest' := rest.replaceFVar v y
    let p ← withAtom y <| withReader (fun c => { c with reps := c.reps.push (a, y) })
      (premise rest' unfold (pending.erase a) rename fresh)
    -- Fix the AST holes at the variable `v`, before it is replaced by its value: a
    -- `let` variable is no pattern for unification.
    let pty ← instantiateMVars (← inferType p)
    let restI ← instantiateMVars rest
    unless pty.isAppOfArity ``ExprCert 14 && restI.isAppOfArity ``ExprCert 14 &&
        (← isDefEq (restI.getArg! 11) ((pty.getArg! 11).replaceFVar y v)) do
      throwError "lift: internal error, cannot certify at the packing of{indentExpr a}"
    mkLetFVars #[y] p
  let α ← inferType v
  let hsym := mkApp4 (mkConst ``Eq.symm [← getLevel α]) α v packed hv
  mkNdrec packed v (← mkLambdaFVars #[v] rest) p hsym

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
        return i.src == src || (i.value.isSome && (← isDefEq i.src src)) |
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

/-- Assign the parameters `ps` left undetermined that are propositions from the
assumptions, by their types. -/
def assumeParams (ps assumptions : Array Lean.Expr) : MetaM Unit := do
  for m in ps do
    let m ← instantiateMVars m
    unless m.isMVar do continue
    for a in assumptions do
      if ← isDefEq (← inferType m) (← inferType a) then
        m.mvarId!.assign a
        break

/-- The parameters of the source definition `c` that its effects `F` leave
undetermined and that are propositions: names, types and binder infos. These
become the assumptions the certificate is stated under. -/
def sourceAssumptions (c : Name) (F : Lean.Expr) :
    MetaM (Array (Name × Lean.Expr × BinderInfo)) := do
  let ci ← getConstInfo c
  let mut ty := ci.type
  let mut ps := #[]
  repeat
    let .forallE n d b bi ← whnfR ty | break
    if bi.isExplicit then break
    let m ← mkFreshExprMVar d (userName := n)
    ps := ps.push (m, n, bi)
    ty := b.instantiate1 m
  let .forallE n τ body _ ← whnfR ty | return #[]
  let E ← withLocalDeclD n τ fun x => do return (← asFree (body.instantiate1 x)).1
  unless ← isDefEq E F do return #[]
  let mut out := #[]
  for (m, n, bi) in ps do
    let m ← instantiateMVars m
    unless m.isMVar do continue
    let t ← instantiateMVars (← inferType m)
    unless (← isProp t) && !t.hasExprMVar do continue
    out := out.push (n, t, bi)
  return out

/-- A source definition `c`, instantiated at the language's parameters: the
term, its input type, its context, its result type as a function of the
argument, and its body. Parameters
are the binders before the argument; they are found by unifying the source's
effects with the language's `F`. -/
def sourceFn (c : Name) (F : Option Lean.Expr) (assumptions : Array Lean.Expr := #[]) :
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
  assumeParams ps assumptions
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
  /-- How the program's input represents the entry point's argument: equality,
  or the packing of a structure. -/
  Rp : Lean.Expr
  structIn : Bool
  /-- For an entry point returning a structure: its packing. -/
  packOut : Option Lean.Expr := none
  γ : Lean.Expr
  iT : Lean.Expr
  oT : Lean.Expr
  /-- The representation of the entry point's results, and its eraser,
  unfolded. -/
  rep : Lean.Expr
  eo : Lean.Expr

def setProgBase (r : RuleInst) (p : ProgCtx) : M Unit := do
  let c ← read
  setShared r
  r.set `γ p.γ
  r.set `γ' p.γ
  r.set `h c.heap
  r.set `iT p.iT
  r.set `oT p.oT
  r.set `Rp p.Rp
  r.set `eo p.eo
  r.set `t p.entry

def binderName (f : Lean.Expr) : Name :=
  if let .lam n .. := f then n else `x

/-- Binder names of a definition's premise: the source's for its argument. -/
def defNames (val : Lean.Expr) : Name → Option Name
  | `r => some `self
  | `x | `y | `i => some (binderName val)
  | _ => none

/-- Replace a source definition applied to an argument by its body. -/
def unfoldSrc (src val : Lean.Expr) (t : Lean.Expr) : Lean.Expr :=
  if t.isApp && t.appFn! == src then val.beta #[t.appArg!] else t

/-- Each definition's body is lifted with its own heartbeat budget, as if it were
declared on its own (`withCurrHeartbeats` around its `premise`): a program's cost is
the sum of its definitions'. -/
partial def trProgram (p : ProgCtx) : List Name → M Lean.Expr
  | [] => do
    let r ← RuleInst.new ``ProgCert.main
    setProgBase r p
    -- The input `i` stands for the source's argument `y` (substituted by it, when equal), so
    -- it alone takes the source's name.
    r.set `hb (← withCurrHeartbeats <| premise (← instantiateMVars (← inferType (← r.arg `hb))) (unfoldSrc p.entry p.val)
      (rename := fun n => if n == `i then some (binderName p.val) else none))
    r.finish
  | c :: cs => do
    if let some d ← pureSourceFn c then return ← trPure p c d cs
    let ctx ← read
    let l := ctx.lang
    let (src, τ, γs, σ, val) ← sourceFn c (if ctx.identity then none else some ctx.F)
      ctx.assumptions
    let δ ← astCtx γs
    let (inp, Ri) ← relFor l τ
    let (out, Ro) ← relForDep l τ σ
    let fnTp := mkApp2 (l.tpC ``Tp.fn) inp out
    let r ← RuleInst.new ``ProgCert.define
    setProgBase r p
    r.set `δ δ
    r.set `δ' γs
    r.set `inp inp
    r.set `out out
    r.set `Ri Ri
    r.set `Ro Ro
    r.set `src src
    r.set `hb (← withCurrHeartbeats <| premise (← instantiateMVars (← inferType (← r.arg `hb))) (unfoldSrc src val)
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
  /-- A pure definition `g`, as the computation `fun y => pure (g y)`, whose result is
  related as any other and also stated to be `g y`, so its uses `g e` are calls whose
  results are traced to `g e`. It is defined in the entry point's context. -/
  trPure (p : ProgCtx) (c : Name) :
      Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Bool → List Name → M Lean.Expr
  | (key, τ, σ, val, isConst), cs => do
    let ctx ← read
    let l := ctx.lang
    let (inp, Ri) ← relFor l τ
    let (out, Rσ) ← relFor l σ
    let g (y : Lean.Expr) := if isConst then key else mkApp key y
    let m ← freeMonad (← forallTelescope (← inferType p.entry) fun _ b => pure b)
    let (src, Ro) ← withLocalDeclD `y τ fun y => do
      let src ← mkLambdaFVars #[y] (← mkAppOptM ``Pure.pure #[m, none, σ, g y])
      -- Its result is `g y`: the postcondition that lets calls trace the value.
      let Ro ← withLocalDeclD `v (l.val out) fun v => withLocalDeclD `a σ fun a => do
        mkLambdaFVars #[y, v, a] (mkAnd (← mkEq a (g y)) (Rσ.beta #[v, a]))
      return (src, Ro)
    -- The body is the definition's, at the argument.
    let unfold (t : Lean.Expr) : Lean.Expr := t.replace fun e =>
      if isConst then (if e == key then some (val.beta #[mkConst ``Unit.unit]) else none)
      else if e.isApp && e.appFn! == key then some (val.beta #[e.appArg!]) else none
    let fnTp := mkApp2 (l.tpC ``Tp.fn) inp out
    let r ← RuleInst.new ``ProgCert.define
    setProgBase r p
    r.set `δ p.γ
    r.set `δ' p.γ
    r.set `inp inp
    r.set `out out
    r.set `Ri Ri
    r.set `Ro Ro
    r.set `src src
    r.set `hb (← withCurrHeartbeats <| premise (← instantiateMVars (← inferType (← r.arg `hb))) unfold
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
              { x with fns := x.fns.push { src, cert := hc, value := some (key, isConst) } })
            (trProgram p cs)
        mkLambdaFVars #[h', ref, hle, hc] rest
    r.set `hk hk
    r.finish

/-- The constant at the head of `e`, if any. -/
def headConst (e : Lean.Expr) : Array Name := e.getAppFn.constName?.toArray

/-- `liftWith` (below), under the entry point's assumptions `as`. -/
def liftWithUnder (name entry : Name) (helpers wrappers : Array Name) (l : Lang)
    (F : Lean.Expr) (identity : Bool) (ps : Array Lean.Expr) (as : Array Lean.Expr)
    (extra : Array Entry) (keyed : Array (Name × Entry)) (unfoldable : Array Name) :
    Term.TermElabM Unit := do
  let (src, τ, γs, σ, val) ← sourceFn entry (if identity then none else some F) as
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
  -- The source types the lift represents itself: the heads its representations index.
  let repHeads ← do
    let repTy ← whnf (← l.rep (← mkFreshExprMVar (← mkAppM ``Language.DataTp #[l.L]))
      (← mkFreshExprMVar (mkSort Level.one)))
    let some I := repTy.getAppFn.constName? | pure #[]
    let .inductInfo ii ← getConstInfo I | pure #[]
    ii.ctors.toArray.filterMapM fun ctor => do
      let (_, _, cty) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels ctor))
      let σ ← whnfR cty.appArg!
      if isValType σ then return none
      return σ.getAppFn.constName?
  let typeCache ← IO.mkRef {}
  let ctx : Ctx :=
    { lang := l, typeCache, Γ', F, sim, identity, repHeads
      heap := mkApp2 (mkConst ``Heap.empty) l.L l.model, table, wrappers, unfoldable
      assumptions := as }
  let (p, prf) ← (show M _ from do
    -- A structure argument is related to the program's input by its packing, and a structure
    -- result is returned packed.
    let inTp ← structTp? l τ
    let out ← withLocalDeclD `y τ fun y => do
      let s := σ.beta #[y]
      if s.containsFVar y.fvarId! then return none
      return (← structTp? l s).map (s, ·)
    let iT (_ : Unit) : MetaM Lean.Expr := do
      if let some it := inTp then return ← dataOfTp l it
      checkStruct l τ
      reflectData l τ
    let base (iT : Lean.Expr) : M ProgCtx := do
      return { entry := src, val, Rp := (← relFor l τ).2, structIn := inTp.isSome
               γ := ← astCtx γs, iT, oT := default, rep := default, eo := default }
    let p : ProgCtx ← match out with
      | some (s, ot) =>
        let g ← withLocalDeclD `a s fun a => do mkLambdaFVars #[a] (← packTerm l s a)
        let (eo, rep) ← withLocalDeclD `y τ fun y => do
          return (← mkLambdaFVars #[y] g, ← mkLambdaFVars #[y] (← reflectRep l (l.val ot)))
        pure { ← base (← iT ()) with oT := ← dataOfTp l ot, rep, eo, packOut := some g }
      | none =>
        let (oT, rep, eo) ← eraserForDep l τ σ
        pure { ← base (← iT ()) with oT, rep, eo }
    return (p, ← instantiateMVars (← trProgram p helpers.toList))).run ctx
  -- The AST, read off the certificate and generalized over the variable type.
  let .app (.app (.app (.app _ astSpec) _) _) _ ← instantiateMVars (← inferType prf) | unreachable!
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
  -- An entry point taking a structure is certified on the inputs packing one (`ProgramCertRel`).
  let common := [(`L, l.L), (`M, l.model), (`ℓ, l.lift), (`γ, p.γ), (`iT, p.iT), (`oT, p.oT),
    (`r, p.rep), (`p, mkConst astName), (`t, src)] ++ (if p.structIn then [(`Ri, p.Rp)] else [])
  let thm ← match p.packOut with
    | none =>
      let rule := if p.structIn then ``ProgramCertRel.of_progCert else ``ProgramCert.of_progCert
      mkRule rule (common ++ [(`hp, prf)])
    | some g => do
      let r ← RuleInst.new
        (if p.structIn then ``ProgramCertRel.of_progCert_map else ``ProgramCert.of_progCert_map)
      for (n, v) in common ++ [(`g, g), (`hp, prf)] do
        r.set n v
        r.synthInstances
      -- The representation of the packing is the identity.
      let hrTy ← instantiateMVars (← inferType (← r.arg `hr))
      r.set `hr (← forallTelescope hrTy fun xs _ => do mkLambdaFVars xs (← mkEqRefl xs.back!))
      r.finish
  let thmTy ← instantiateMVars (← inferType thm)
  let thm ← mkLambdaFVars (ps ++ as) thm
  let thmTy ← mkForallFVars (ps ++ as) thmTy
  try
    addDecl <| .thmDecl { name := name ++ `cert, levelParams := [], type := thmTy, value := thm }
  catch ex =>
    throwError "lift: internal error, the generated certificate does not check:\n{ex.toMessageData}"

/-- Lift `entry`, with the given helpers in dependency order and operation
wrappers, by the lift `l.lift` (with its parameters `ps` as free variables),
or the identity lift. Adds `name.ast` and `name.cert`. -/
def liftWith (name entry : Name) (helpers wrappers : Array Name) (l : Lang)
    (F : Lean.Expr) (identity : Bool) (ps : Array Lean.Expr)
    (extra : Array Entry) (keyed : Array (Name × Entry)) (unfoldable : Array Name) :
    Term.TermElabM Unit := do
  -- The entry point's assumptions, as hypotheses (local instances, if classes) for the
  -- whole lift: the certificate is stated under them.
  let hyps ← if identity then pure #[] else sourceAssumptions entry F
  withLocalDecls (hyps.map fun (n, t, bi) => (n, bi, fun _ => pure t)) fun as =>
    liftWithUnder name entry helpers wrappers l F identity ps as extra keyed unfoldable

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
