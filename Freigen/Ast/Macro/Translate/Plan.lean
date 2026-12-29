module

public import Freigen.Ast.Macro.Translate.Match

public meta section

/-!
Choose the next step for a computation or a pending operand.
The driver opens binders and resumes planning after the scope changes.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

variable {l : LiftEnv}

def unsupported (what : String) (e : Lean.Expr) : MetaM α :=
  throwError "lift: unsupported {what}{indentExpr e}"

def planExit (goal : Goal l) (kind : Exit) (v : Lean.Expr)
    (put : Lean.Expr → Lean.Expr) : M l Step := do
  let ty ← inferType v
  if let some step ← planOperand v ty (.source put) then return step
  let rule := match kind with
    | .ret => ``ExprCert.ret
    | .yield => ``ExprCert.yield
    | .done => ``ExprCert.done
  let r ← RuleInst.new rule
  setBase r goal
  r.set `a v
  concludeIn r goal
  let rel ← instantiateMVars (← inferType (← r.arg `hR))
  if kind != .ret || (!(← isObj ty) && (← whnfR rel).isAppOfArity ``Eq 3) then
    match ← represent rel with
    | .ok p => r.set `hR p
    | .error t =>
      return .bindFirst t (.source fun y => put (v.replace fun e => if e == t then some y else none))
  return .apply r

private def finishBranch (r : RuleInst) (goal : Goal l) (source : Lean.Expr) : M l Step := do
  concludeIn r goal
  unless ← matchDefEq (← exprConclusion r.concl).source source do
    throwError "lift: `{r.name}` does not match the source{indentExpr source}"
  setRels r
  return .apply r

private def branchCandidate (entry : Entry) (goal : Goal l) (x c : Lean.Expr)
    (rebuild : Lean.Expr → Lean.Expr) (rule : Name) : M l (Option Step) := do
  let r ← RuleInst.new rule
  setBase r goal
  match entry with
  | .registered name _ =>
    let r0 ← RuleInst.new name
    let as0 ← exprConclusion r0.concl
    unless (← isDefEq as0.lang l.L) && (← isDefEq as0.model l.model) do return none
    r0.synthInstances
    unless ← matchDefEq as0.source.appArg! c do return none
    let ast ← instantiateMVars as0.ast
    let (some ``Expr.builtin, #[_, _, _, _, _, _, builtin, args, _]) :=
      (ast.getAppFn.constName?, ast.getAppArgs) | return none
    -- Operands that are not variables are bound first.
    for (_, m, _) in r0.args do
      let v ← instantiateMVars m
      if v.hasExprMVar then continue
      if (← isObjType l (← instantiateMVars (← inferType m))) && !(← isAtom v) &&
          (x.find? (· == v)).isSome then
        let swap (y : Lean.Expr) := rebuild (x.replace fun t => if t == v then some y else none)
        return some (.bindFirst v (.source swap))
    r.set `b builtin
    r.set `args args
  | .pattern e =>
    let (ms, _, body) ← lambdaMetaTelescope e.pattern
    unless ← matchDefEq body c do return none
    let vals ← ms.mapM instantiateMVars
    for i in 0...<vals.size do
      let ty ← instantiateMVars (← inferType ms[i]!)
      if (← isObjType l ty) && !(← isAtom vals[i]!) then
        let v := vals[i]!
        let swap (y : Lean.Expr) := rebuild (x.replace fun t => if t == v then some y else none)
        return some (.bindFirst v (.source swap))
    let argVals ← vals.mapM fun v => do
      if (← inferType v).isType then reflectTp l v else pure v
    for (n, f) in e.args do
      if n == `b || n == `args then r.set n (f.beta argVals)
  return some (← finishBranch r goal (rebuild x))

/-- A branch on a decidable proposition `if h : p then … else …`. Its
condition is computed by the builtin that decides `p`, or is `b` itself for
`p := b = true`, and each branch is certified under its side of `p`. -/
def planBranch (goal : Goal l) (x condition inst : Lean.Expr) (cont : Option Lean.Expr)
    (rebuild : Lean.Expr → Lean.Expr) : M l Step := do
  let c ← mkAppOptM ``decide #[condition, inst]
  let entries := (← entriesFor c).filter (·.isValue)
  let rule := if cont.isSome then ``ExprCert.dite else ``ExprCert.dite_tail
  -- Registered decisions take precedence over builtin patterns.
  let (registered, patterns) := entries.partition fun entry =>
    match entry with | .registered .. => true | _ => false
  for entry in registered ++ patterns do
    if let some step ← tryCandidate (branchCandidate entry goal x c rebuild rule) then return step
  -- A boolean (`if h : b then`, `p := b = true`): no builtin, the AST branches on the
  -- atom representing `b`, so the source keeps `b` and its proofs about it.
  if let some (_, b, tru) := condition.eq? then
    if tru.isConstOf ``Bool.true then
      let cv ← mkFreshExprMVarQ q(Bool)
      let hc ← match ← represent (← mkEq cv b) with
        | .ok hc => pure hc
        | .error t =>
          let swap (y : Lean.Expr) := rebuild (x.replace fun e => if e == t then some y else none)
          return .bindFirst t (.source swap)
      let r ← RuleInst.new (if cont.isSome then ``ExprCert.dite_bool else ``ExprCert.dite_bool_tail)
      setBase r goal
      r.set `c (← instantiateMVars cv)
      r.set `b b
      r.set `hc hc
      return ← finishBranch r goal (rebuild x)
  throwError "lift: no builtin decides the condition{indentExpr condition}"

def planAction (goal : Goal l) (action : Lean.Expr) (cont : Option Lean.Expr)
    (rebuild : Lean.Expr → Lean.Expr) : M l Step := do
  let mut x := action.consumeMData.headBeta
  let wrappers := (← read).wrappers
  let mut seen := #[]
  while wrappers.any x.getAppFn.isConstOf do
    if seen.contains x then throwError "lift: cyclic operation wrapper{indentExpr x}"
    seen := seen.push x
    let some next ← unfoldDefinition? x | unsupported "operation wrapper" x
    x := next.consumeMData.headBeta
  let f := x.getAppFn
  if let (some ``dite, #[_, condition, inst, _, _]) := (f.constName?, x.getAppArgs) then
    return ← planBranch goal x condition inst cont rebuild
  let pos := if cont.isSome then RuleKind.bind else .tail
  let entries := (← entriesFor x).filter fun e => match e with
    | .registered _ k => k == pos
    | .pattern _ => !e.isValue
  if let some step ← selectRule entries x (.source rebuild) pos goal then return step
  checkVisibility x
  noMatch entries x
  if let some c := f.constName? then
    if ← isMatcher c then
      throwError "lift: pattern matching (including destructuring) is not supported{indentExpr x}"
    throwError "lift: call to `{c}`, which is neither a listed helper nor an operation{indentExpr x}"
  unsupported "construct" x

def planValue (goal : Goal l) (v : Lean.Expr) (focus : Focus) : M l Step := do
  let v := v.consumeMData
  -- A field of a structure: of one built in the source, or one with an atom packing it.
  let v' ← match ← (if (← read).hasPackings then astOf v else pure none) with
    | some P => pure P
    | none => whnfStruct v
  if v' != v then
    if ← isAtom v' then return .rewrite (focus.put v')
    return .bindFirst v' focus
  -- A field of a structure nothing packs yet (a call's result): the structure first, as
  -- a value the rest of the source then uses.
  if let some root ← structRoot? v then
    let v ← whnfStruct v
    let inner := focus.inside fun r => v.replace fun e => if e == root then some r else none
    let entries := (← entriesFor root).filter (·.isValue)
    if let some step ← selectRule entries root inner .value goal then return step
  let mut entries := (← entriesFor v).filter (·.isValue)
  if let some xs := vecLitElems? v then
    entries := entries.push (.pattern (← vecLitEntry l xs.size))
  if let some step ← selectRule entries v focus .value goal then return step
  checkVisibility v
  noMatch entries v
  unsupported "value" v

def planStep (goal : Goal l) (view : View) : M l Step := do
  match view with
  | .localLambda n ty v b => return .localLambda n ty v b
  | .exit kind v put => planExit goal kind v put
  | .bind x cont put =>
    if let some (_, _, _, v) := x.app4? ``Pure.pure then return .rewrite (mkApp cont v)
    planAction goal x (some cont) put
  | .tail x => planAction goal x none id
  | .letValue n ty v b nd =>
    let obj ← isObj ty
    -- A structure is substituted once its fields are atoms, so they are
    -- computed once and its projections cost nothing.
    if !obj then if let some _ ← structTpOf? v then
      let T ← normPack (← packTerm l ty v)
      for leaf in tupleLeaves T do
        if (← isAstTerm leaf) || !(v.find? (· == leaf)).isSome then continue
        return .bindFirst leaf (.source fun y =>
          .letE n ty (v.replace fun e => if e == leaf then some y else none) b nd)
    if (← isAtom v) || !obj then return .rewrite (b.instantiate1 v)
    return .bindFirst v (.source fun y => .letE n ty y b nd)

end Freigen.Ast.Macro
