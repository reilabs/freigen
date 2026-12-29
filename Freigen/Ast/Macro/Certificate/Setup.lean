module

public import Freigen.Ast.Macro.Translate.Scope
public import Freigen.Ast.Macro.Translate.Parse

public meta section

/-!
Fill the arguments shared by certificate rules. Set result relations after matching the source.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

variable {l : LiftEnv}

/-- Set the arguments every certificate rule shares: the context, and the
result type when the rule states it. -/
def setShared (r : RuleInst) : M l Unit := do
  let c ← read
  r.set `L l.L
  r.set `M l.model
  -- Rules over the identity lift state no source effects of their own.
  for (n, v) in [(`Γ', c.Γ'), (`F, c.F)] do
    if r.args.any (·.1 == n) then r.set n v
  r.synthInstances
  if r.args.any (·.1 == `spec) then r.set `spec l.sim

/-- The result relation is fixed later, by `concludeIn`: its type may mention
operation results that are only known once the rule is matched. -/
def setBase (r : RuleInst) (goal : Goal l) : M l Unit := do
  let c ← read
  setShared r
  r.set `h c.heap
  r.set `γ goal.context
  if r.args.any (·.1 == `γ') then r.set `γ' goal.context
  if r.args.any (·.1 == `o) then r.set `o goal.output

/-- Fix the context, result type and result relation of a rule's conclusion. -/
def concludeIn (r : RuleInst) (goal : Goal l) : MetaM Unit := do
  let a ← exprConclusion r.concl
  unless (← isDefEq a.context goal.context) && (← isDefEq a.output goal.output) &&
      (← isDefEq a.relation goal.relation) do
    throwError "lift: `{r.name}` concludes in the wrong context, result type or relation"

/-- Choose the relations of a rule's intermediate results that are still
open (`Ri`, `Ro`, and `Rb` for what an operation's blocks return), from their
source types. An AST type the rule leaves open (a hint's result type) is the
source type's representation. -/
def setRels (r : RuleInst) : M l Unit := do
  for n in [`Ri, `Ro, `Rb] do
    let some (_, m, _) := r.args.find? (·.1 == n) | continue
    if ← m.mvarId!.isAssigned then continue
    let .forallE _ vt (.forallE _ σ _ _) _ ← whnf (← instantiateMVars (← inferType m)) | continue
    let σ ← instantiateMVars σ
    if σ.hasExprMVar then continue
    let (t, R) ← relFor l σ
    let vt ← instantiateMVars vt
    if let some (_, _, a) := vt.app3? ``Language.Model.V then
      if let some (_, _, data) := a.app3? ``Subtype.val then
        if data.isMVar then discard <| isDefEq data (← dataOfTp l t)
      else if a.isMVar then
        discard <| isDefEq a t
    r.set n R

end Freigen.Ast.Macro
