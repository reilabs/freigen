module

public import Freigen.Ast.Macro.Translate.Plan
public import Freigen.Ast.Macro.Certificate.Premise

public meta section

/-!
`certifyBody` returns an `ExprCert` proof whose type contains the translated AST.
It parses the source and asks the planner for a step. For a rule application,
`discharge` proves the premises, calling `certifyBody` again for nested expressions.
`finish` substitutes the inferred arguments into the rule application.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

variable {l : LiftEnv}

/-- Move to a larger heap: every function certificate is moved along. -/
def withHeap (h' hle : Lean.Expr) (k : M l α) : M l α := do
  let fns ← (← read).fns.mapM fun i => do
    let cert ← mkRule ``FnCert.mono [(`hf, i.cert), (`h', h'), (`hle, hle)]
    return { i with cert }
  withReader (fun c => { c with heap := h', fns }) k

/-- Prove the continuation `hk` of a helper or local lambda. Run `k` with the
old certificates moved to a larger heap and the new function in scope.
Abstract over the heap, function reference, heap extension proof and `FnCert`. -/
def withFunction (name : Name) (fn : PreparedFunction l) (k : M l Lean.Expr) : M l Lean.Expr := do
  let c ← read
  let fnTp := l.fnTp fn.inp fn.out
  withLocalDeclDQ `h' q(Heap _ $(l.model)) fun h' =>
    withLocalDeclDQ name (l.val fnTp) fun ref => do
    withLocalDeclD `hle (← mkAppM ``LE.le #[c.heap, h']) fun hle => do
    let certTy ← mkAppOptM ``FnCert #[l.L, l.model, c.Γ', c.F, none, l.sim,
      fn.δ, fn.sourceCtx, fn.inp, fn.out, fn.source.inputType, fn.source.resultFamily,
      h', ref, fn.Ri, fn.Ro, fn.src]
    withLocalDeclD `hc certTy fun cert => do
      let rest ← withHeap h' hle <|
        withReader (fun x => { x with fns := x.fns.push { toPreparedFunction := fn, cert } }) k
      mkLambdaFVars #[h', ref, hle, cert] rest

def certifyLet (visit : Visit l) (goal : Goal l) (r : RuleInst) (x : Lean.Expr)
    (focus : Focus) (val : Option Lean.Expr) : M l Lean.Expr := do
  let rebuild := focus.put
  discharge visit r (skip := #[`hk])
  let k ← r.arg `k
  let .forallE kn dom _ _ ← whnfR (← instantiateMVars (← inferType k)) |
    throwError "lift: internal error, `{r.name}` has no continuation"
  -- Named after the source's `let`, if the value is one.
  let n := if let .letE n .. := rebuild x then n else `x
  -- The AST's value: the source's, or its packing for a packed result (`val`).
  trace[Freigen.lift] "binder {n}"
  let v := val.getD x
  withLetDecl n (← inferType v) v fun y => do
    let resume := withAtom y (visit { goal with source := rebuild y })
    let p ← match focus with
      | .source _ => resume
      | .packing _ =>
        let key := x.consumeMData
        if ((← read).findPacking? (· == key)).isSome then
          throwError "lift: repeated packing request{indentExpr x}"
        withRep { source := key, target := y } resume
    let e := (← exprConclusion (← instantiateMVars (← inferType p))).ast
    unless ← isDefEq k (.lam kn dom (e.abstract #[y]) .default) do
      throwError "lift: internal error, cannot close the continuation of `{r.name}`"
    -- `p` certifies the continuation `k` was just closed with, so its type is the premise's
    -- up to how types are spelled (`(model P).V t` in rules, the source's types here).
    -- Unifying the two would walk the whole rest of the AST at every `let`: depth and time
    -- linear in the rest of the body. The kernel checks the certificate.
    (← r.arg `hk).mvarId!.assign (← mkLetFVars #[y] p)
  r.finish

/-- Supply the argument and result relations to a function definition rule. -/
def setFunctionRelations (r : RuleInst) (fn : PreparedFunction l) : MetaM Unit := do
  r.set `inp fn.inp
  r.set `out fn.out
  r.set `Ri fn.Ri
  r.set `Ro fn.Ro

/-- Prepare the lambda where its captures are in scope. Only the rest of the
`let` can call it, so prove its body before entering `withFunction`. -/
def certifyLocalLambda (visit : Visit l) (goal : Goal l) (n : Name) (ty v b : Lean.Expr) : M l Lean.Expr := do
  let .lam _ _ body _ := v | unsupported "local lambda" v
  if body.isLambda then
    throwError "lift: local lambdas with several arguments are not supported{indentExpr v}"
  withLocalDeclD n ty fun localFn => do
    let source ← Source.ofExpr localFn v
    let ctx ← read
    let fn ← prepareFunction l ctx.F goal.context source
    let r ← RuleInst.new ``ExprCert.lam
    setBase r goal
    setFunctionRelations r fn
    r.set `src source.body
    concludeIn r goal
    r.set `t goal.source
    r.set `hb (← premise visit (← instantiateMVars (← inferType (← r.arg `hb))))
    -- Bind the lambda once so calls in the continuation share its body.
    let rest ← withFunction n fn (visit { goal with source := b.instantiate1 localFn })
    let hk := mkApp (← mkLambdaFVars #[localFn] (← instantiateMVars rest)) v
    r.set `hk hk
    r.finish

partial def certifyBody (goal : Goal l) : M l Lean.Expr := do
  let source := (← instantiateMVars goal.source).consumeMData.headBeta
  let goal := { goal with source }
  let mut step ← planStep goal (← parseSource source)
  repeat
    match step with
    | .rewrite next =>
      if next == source then throwError "lift: source did not change{indentExpr source}"
      return ← certifyBody { goal with source := next }
    | .bindFirst term focus =>
      trace[Freigen.lift] "bind {term}"
      step ← planValue goal term focus
      if let .bindFirst next _ := step then
        if next == term then throwError "lift: cannot reduce operand{indentExpr term}"
    | .localLambda n ty v b => return ← certifyLocalLambda certifyBody goal n ty v b
    | .bindLet r x focus packed =>
      return ← withTraceNode `Freigen.lift (fun _ => return m!"let via {r.name}") do
        certifyLet certifyBody goal r x focus packed
    | .apply r =>
      return ← withTraceNode `Freigen.lift (fun _ => return m!"apply {r.name}") do
        discharge certifyBody r
        r.finish

end Freigen.Ast.Macro
