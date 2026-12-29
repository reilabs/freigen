module

public import Freigen.Ast.Cert.Basic
public meta import Lean
public meta import Qq.MetaM

public meta section

/-!
Apply a certificate theorem to fresh metavariables, one per binder.
The application stays fixed. Lean stores assignments in its metavariable
context, so all users of the same `RuleInst` see the same assignments.

For example, `ProgCert.main` expects a proof `hb` whose type mentions
`?body i`. Unifying `?hb` with a proof for a concrete expression lets Lean
infer `?body`. The conclusion then contains `Program.main` applied to that body.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

/-- A certificate theorem applied to fresh metavariables. -/
structure RuleInst where
  /-- Theorem name. -/
  name : Name
  concl : Q(Prop)
  term : Q($concl)
  /-- Binder name, metavariable and binder kind for each argument. -/
  args : Array (Name × Lean.Expr × BinderInfo)

def RuleInst.new (c : Name) : MetaM RuleInst := do
  let theoremConst ← mkConstWithFreshMVarLevels c
  let (ms, bis, concl) ← forallMetaTelescope (← inferType theoremConst)
  let args ← Array.zipWithM (fun m bi => do
    return ((← m.mvarId!.getDecl).userName, m, bi)) ms bis
  return { name := c, term := mkAppN theoremConst ms, args, concl }

/-- Return the original metavariable. Use `instantiateMVars` to read its current value. -/
def RuleInst.arg (r : RuleInst) (n : Name) : MetaM Lean.Expr := do
  let some (_, m, _) := r.args.find? (·.1 == n) |
    throwError "lift: rule `{r.name}` has no argument `{n}`"
  return m

/-- Unify a named argument with `v`. This can also assign other arguments. -/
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

/-- Synthesize instances, substitute assignments and reject remaining expression holes. -/
def RuleInst.finish (r : RuleInst) : MetaM Lean.Expr := do
  r.synthInstances
  let t ← instantiateMVarsQ r.term
  if t.hasExprMVar then
    let missing ← r.args.filterMapM fun (n, m, _) => do
      return if (← instantiateMVars m).hasExprMVar then some n else none
    throwError "lift: could not determine the arguments {missing.toList} of `{r.name}`"
  return t

/-- Apply a rule to named arguments; the others are inferred. -/
def mkRule (c : Name) (args : List (Name × Lean.Expr)) : MetaM Lean.Expr := do
  let r ← RuleInst.new c
  for (n, v) in args do r.set n v
  r.finish

/-- Named arguments of an `ExprCert` conclusion. -/
structure ExprConclusion where
  /-- Universe levels of source contexts, effects and the simulation. -/
  c : Level
  u : Level
  w : Level
  lang : Q(Language)
  model : Q(Language.Model $lang)
  contexts : Q(Type c)
  effects : Q($contexts → Type u)
  inst : Q(Eff.Spec.{c,u,0} $effects)
  spec : Q(@Free.SimSpec.{0,0,0,c,u,w} _ _ (Language.denote $lang $model) _ $effects $inst)
  context : Q(Language.Ctx $lang)
  sourceContext : Q($contexts)
  output : Q(Language.Tp $lang)
  result : Q(Type)
  heap : Q(Heap $lang $model)
  ast : Q(Ast.Expr $lang (Language.Model.V $model) $context $output)
  relation : Q(Language.Model.V $model $output → $result → Prop)
  source : Q(@Free _ $effects $inst $sourceContext $result)

/-- Decode the universe levels and arguments of an `ExprCert` application. -/
def exprConclusion? (ty : Lean.Expr) : Option ExprConclusion := do
  let (.const ``ExprCert [c, u, w], #[lang, model, contexts, effects, inst, spec,
      context, sourceContext, output, result, heap, ast, relation, source]) :=
    (ty.getAppFn, ty.getAppArgs) | none
  return { c, u, w, lang, model, contexts, effects, inst, spec, context, sourceContext,
           output, result, heap, ast, relation, source }

def exprConclusion (ty : Lean.Expr) : MetaM ExprConclusion := do
  let some a := exprConclusion? ty | throwError "lift: expected ExprCert, got{indentExpr ty}"
  return a

end Freigen.Ast.Macro
