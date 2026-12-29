module

public import Freigen.Ast.Macro.Translate.Scope

public meta section

/-!
Find call rules for visible helpers and local lambdas. Try them before the indexed rules.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open scoped Qq

variable {l : LiftEnv}

/-- Match the original call. Nullary helpers receive a unit literal in the AST. -/
def callEntry (fn : PreparedFunction l) : MetaM Pattern := do
  let f := fn.source
  let patternFor (pattern : Lean.Expr) (rule tail : Name) (out : Lean.Expr)
      (common : RuleArgs) : Pattern :=
    let form := if f.context.isNone then Form.pureCall else .action tail (some common)
    { pattern, rule, form, args := (`out, out) :: common }
  let common : RuleArgs := [(`src, fn.src), (`αo, f.resultFamily), (`Ro, fn.Ro)]
  let some τ := f.input | do
    let tp : l.DataTp := q(DataTp.unit)
    let unit := q(Unit.unit)
    return patternFor f.app ``ExprCert.appLit ``ExprCert.appLit_tail fn.out
      ((`tp, tp) :: (`c, unit) :: (`y, unit) :: common)
  withLocalDeclD `x τ fun x => do
    let const (v : Lean.Expr) := argFn l #[x] fun _ _ => return v
    let y ← argFn l #[x] fun ys _ => return ys[0]!
    let args ← common.mapM fun (n, v) => return (n, ← const v)
    return patternFor (← mkLambdaFVars #[x] (mkApp f.app x)) ``ExprCert.app ``ExprCert.app_tail
      (← const fn.out) ((`inp, ← const fn.inp) :: (`y, y) :: args)

def PreparedFunction.matches (fn : PreparedFunction l) (app : Lean.Expr) : Bool :=
  defKey? app == some fn.source.key

def checkVisibility (app : Lean.Expr) : M l Unit := do
  let some key := defKey? app | return
  let c ← read
  if c.helpers.contains key && !c.fns.any (·.matches app) then
    throwError "lift: helper `{app.getAppFn}` is not in scope, list callees first in `using`"

def entriesFor (app : Lean.Expr) : M l (Array Entry) := do
  let c ← read
  let calls ← c.fns.filterMapM fun i => do
    unless i.matches app do return none
    return some (Entry.pattern (← callEntry i.toPreparedFunction))
  let static := match app.getAppFn.constName? with
    | some n => c.table.getD n #[]
    | none => #[]
  return calls ++ static

/-- Report a head symbol whose entries do not match. -/
def noMatch (entries : Array Entry) (x : Lean.Expr) : MetaM Unit := do
  unless entries.isEmpty do
    let hints := entries.filterMap (·.hint)
    let hint := if hints.isEmpty then "" else s!"; {hints[0]!}"
    throwError "lift: no rule matches this form{hint}{indentExpr x}"

end Freigen.Ast.Macro
