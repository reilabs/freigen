module

public import Freigen.Ast.Macro.Translate.Parse
public import Freigen.Ast.Macro.Translate.Resolve
public import Freigen.Ast.Macro.Representation.Representatives
public import Freigen.Ast.Macro.Certificate.Setup

public meta section

/-!
Match a source expression against one rule at a time. Return the first
missing operand or a rule instance ready for its premises.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

variable {l : LiftEnv}

/-- Unification for matching the source. It may unfold the language, the lift,
reducible definitions, instances and structure projections, together with
their auxiliary definitions (such as compiled pattern matches), and type
synonyms, but never user definitions of values. -/
def matchDefEq (a b : Lean.Expr) : M l Bool := do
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

inductive Focus
  | source (put : Lean.Expr → Lean.Expr)
  | packing (original : Lean.Expr)

def Focus.put : Focus → Lean.Expr → Lean.Expr
  | .source f => f
  | .packing s => fun _ => s

def Focus.inside (focus : Focus) (f : Lean.Expr → Lean.Expr) : Focus :=
  match focus with
  | .source put => .source (put ∘ f)
  | .packing s => .packing s

inductive Step
  | rewrite (source : Lean.Expr)
  | bindFirst (term : Lean.Expr) (focus : Focus)
  | bindLet (rule : RuleInst) (term : Lean.Expr) (focus : Focus) (packed : Option Lean.Expr)
  | apply (rule : RuleInst)
  | localLambda (name : Name) (ty rhs body : Lean.Expr)

inductive Binding
  | source (term : Lean.Expr)
  | packing (term : Lean.Expr)

/-- Bind source fields before constructing the tuple that represents them. -/
def packBind? (v : Lean.Expr) : M l (Option Binding) := do
  let some _ ← structTpOf? v |
    -- A value the lift represents, read off a packed structure (`a.w`): its AST term.
    let some r ← liftRepOf? v | return none
    let N ← normPack (← repOf (← l.erase r v))
    if (← isAtom N) || !(← isAstTerm N) then return none
    return some (.packing N)
  if let some P ← astOf v then
    if ← isAtom P then return none
  let N ← normPack (← packTerm l (← instantiateMVars (← inferType v)) v)
  if ← isAtom N then return none
  -- A structure nothing packs (a call's result) is bound itself, as it is in the source.
  -- A structure's constructor application is packed by its fields; any other value with an
  -- entry (a call, an array or vector builtin, a vector literal) is bound as it is.
  let byFields := (← isConstructorApp v) && (← structView? (← inferType v)).isSome
  if (← astOf v).isNone && !byFields && ((vecLitElems? v).isSome ||
      !((← entriesFor v).filter (·.isValue)).isEmpty) then
    return some (.source v)
  for leaf in tupleLeaves N do
    unless ← isAstTerm leaf do
      return some (.source ((← structRoot? leaf).getD leaf))
  return some (.packing N)

/-- An operand can be a source subterm or a packing needed only in the AST. -/
def planOperand (v ty : Lean.Expr) (focus : Focus) : M l (Option Step) := do
  if ← isObj ty then
    if ← isAtom v then return none
    return some (.bindFirst v focus)
  match ← packBind? v with
  | none => return none
  | some (.packing t) => return some (.bindFirst (← lookupRep t) (.packing (focus.put v)))
  | some (.source t) =>
    let put (y : Lean.Expr) := v.replace fun e => if e == t then some y else none
    return some (.bindFirst t (focus.inside put))

/-- Types the rule leaves to the source, such as a hint's result type: if the
rule's source returns a type it leaves open, reflect the source's result type
into the rule's representation of it; if it returns the values of an unknown
object type, into that type. Types that cannot be reflected are rejected. -/
def reflectResult (r : RuleInst) (ruleSrc x : Lean.Expr) : M l Unit := do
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
  let some (_, _, t) := σR.app3? ``Language.Model.V | return
  if t.isMVar then
    discard <| isDefEq t (← reflectTp l σX)
  else if let some (_, _, data) := t.app3? ``Subtype.val then
    if data.isMVar then discard <| isDefEq data (← reflectData l σX)

def matchRegistered (rule : Name) (kind : RuleKind) (x : Lean.Expr)
    (focus : Focus) (goal : Goal l) : M l (Option Step) := do
  let rebuild := focus.put
  let c ← read
  let r ← RuleInst.new rule
  let a ← exprConclusion r.concl
  -- The result relation is fixed only once the source is matched: a source
  -- whose result type mentions an operand (`Circuit.intOp op a b`) states it
  -- with the operand as the program wrote it, which may since have been bound
  -- to a variable. So is the result type: a tail rule may state it through an
  -- index of the source (a hint's shape, `sh.tp`), which only the source fixes.
  let fixed := #[(a.lang, l.L), (a.model, l.model), (a.contexts, c.Γ'), (a.effects, c.F),
    (a.spec, l.sim), (a.context, goal.context), (a.sourceContext, goal.context), (a.heap, c.heap)]
  for (field, v) in fixed do
    unless ← isDefEq field v do return none
  r.synthInstances
  if kind == .value then
    -- The rule's value, matched against the source's. The continuation is
    -- the source itself: abstracting the value out of it is ill-typed where
    -- the source's proofs mention the value, which is only bound later, by a
    -- `let`. Rules sharing a head symbol (`+` on fields and on wires) differ
    -- in the continuation's domain.
    let pat := a.source.appArg!
    let tk ← withLocalDeclD `x (← inferType x) fun y => do mkLambdaFVars #[y] (rebuild x)
    unless ← isDefEq (← r.arg `tk) tk do return none
    unless ← matchDefEq pat x do return none
  else
    let src ← instantiateMVars a.source
    if kind == .bind then
      let some action := boundAction? src | return none
      reflectResult r action x
    else
      reflectResult r src x
  let src ← instantiateMVars a.source
  unless ← matchDefEq src (rebuild x) do return none
  unless ← isDefEq a.output goal.output do return none
  unless ← isDefEq a.relation goal.relation do return none
  -- Operands that are not variables are bound first.
  for (_, m, _) in r.args do
    let v ← instantiateMVars m
    if v.hasExprMVar then continue
    let operand := focus.inside fun y => x.replace fun t => if t == v then some y else none
    if let some step ← planOperand v (← instantiateMVars (← inferType m)) operand then
      if let .bindFirst t (.source _) := step then
        unless (x.find? (· == t)).isSome do
          throwError "lift: cannot bind the operand{indentExpr t}\nof `{rule}`"
      return some step
  setRels r
  if kind == .value then return some (.bindLet r x focus none)
  return some (.apply r)

def matchPattern (e : Pattern) (x : Lean.Expr) (focus : Focus) (pos : RuleKind)
    (goal : Goal l) : M l (Option Step) := do
  let rebuild := focus.put
  let (ms, _, body) ← lambdaMetaTelescope e.pattern
  unless ← matchDefEq body x do return none
  let vals ← ms.mapM instantiateMVars
  -- Operands that are not variables are bound first, one at a time.
  for i in 0...<vals.size do
    let ty ← instantiateMVars (← inferType ms[i]!)
    let operand := focus.inside fun y => e.pattern.beta (vals.set! i y)
    if let some step ← planOperand vals[i]! ty operand then return some step
  let (rule, args) := match e.form, pos with
    | .action tailRule tailArgs, .tail => (tailRule, tailArgs.getD e.args)
    | _, _ => (e.rule, e.args)
  let r ← RuleInst.new rule
  setBase r goal
  -- Type variables become object types, but only where an argument uses them
  -- (a tail branch's result type is never reflected, so it may be any type).
  let used ← vals.mapIdxM fun i _ => args.anyM fun (_, f) =>
    lambdaTelescope f fun xs _ => do
      if h : i < xs.size then
        return (← instantiateMVars (f.beta xs)).containsFVar xs[i].fvarId!
      return false
  let argVals ← vals.mapIdxM fun i v => do
    if (← inferType v).isType && used[i]! then reflectOrPack l v else pure v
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
        | none => normPack (← packTerm l (← instantiateMVars (← inferType v)) v)
      unless ← isAtom P do throwError "lift: internal error, no atom packs{indentExpr v}"
      return P
  for (n, f) in args do
    if packed && n == `r then continue
    r.set n (f.beta argVals)
  if packed then
    r.set `r (← if packedRes then packTerm l (← instantiateMVars (← inferType x)) x
      else pure x)
  if let .pureCall := e.form then
    -- The rest of the source, as it is: `pure (g e) >>= fun _ => rest` is `rest`.
    let .forallE n d _ _ ← whnfR (← instantiateMVars (← inferType (← r.arg `tk))) |
      throwError "lift: internal error, `{rule}` has no continuation"
    r.set `tk (← withLocalDeclD n d fun a => mkLambdaFVars #[a] (rebuild x))
  else if let .value := e.form then r.set `t (rebuild x)
  concludeIn r goal
  -- The conclusion's source must be the source.
  let src := (← exprConclusion r.concl).source
  unless ← matchDefEq src (rebuild x) do
    throwError "lift: `{rule}` does not match the source{indentExpr (rebuild x)}"
  setRels r
  -- A saturated curried call needs one more atom for the tuple itself.
  -- Keep the original application in the source while building the AST pairs.
  if vals.size > 1 && (rule == ``ExprCert.app || rule == ``ExprCert.app_tail) then
    match ← represent (← inferType (← r.arg `hxy)) with
    | .ok proof => r.set `hxy proof
    | .error t => return some (.bindFirst t (.packing (rebuild x)))
  -- A packed result is recorded for the source value, which stays in the source.
  if packedRes then
    return some (.bindLet r x (.packing (rebuild x)) (some (← instantiateMVars (← r.arg `r))))
  if let .value := e.form then return some (.bindLet r x focus none)
  return some (.apply r)

/-- Restore Lean's assignments if the rule fails to match or needs an operand
bound first. In the latter case, resolve the operand before restoring the state. -/
def tryCandidate (candidate : M l (Option Step)) : M l (Option Step) := do
  let saved ← (saveState : MetaM Meta.SavedState)
  match ← candidate with
  | none =>
    (saved.restore : MetaM Unit)
    return none
  | some (.bindFirst term focus) =>
    let term ← instantiateMVars term
    (saved.restore : MetaM Unit)
    if term.hasExprMVar then throwError "lift: unresolved operand{indentExpr term}"
    return some (.bindFirst term focus)
  | result => return result

def selectRule (entries : Array Entry) (x : Lean.Expr) (focus : Focus)
    (pos : RuleKind) (goal : Goal l) : M l (Option Step) := do
  for e in entries do
    let rule := match e with | .registered n _ => n | .pattern p => p.rule
    trace[Freigen.lift] "try {rule} at {x.getAppFn}"
    let step ← tryCandidate do
      match e with
      | .registered rule kind => matchRegistered rule kind x focus goal
      | .pattern p => matchPattern p x focus pos goal
    if step.isSome then return step
  return none

end Freigen.Ast.Macro
