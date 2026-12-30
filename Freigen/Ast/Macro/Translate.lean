module

public import Freigen.Ast.Macro.Translate.Certify

public meta section

/-!
Build a `ProgCert` proof. Its type contains the program AST that `Output` extracts.

Two kinds of state matter here.

* Lean keeps metavariable assignments in `MetaM`. A `RuleInst` holds a theorem
  applied to fresh metavariables. `r.set` unifies an argument with a term, so
  supplying a body proof can also determine the AST in its type.
* `Ctx` is read-only. `withFunction` extends the heap and callable functions
  for the recursive call. On return the old scope is back, and Lean still
  knows the assignments made during the call.

For helpers `f` and `g`, the proof nests two applications of `ProgCert.define`
around `ProgCert.main`. Each `define` takes a proof of the helper body (`hb`)
and a proof of the remaining program with that helper in scope (`hk`).
`main` needs only the entry body proof.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

variable {l : LiftEnv}

/-- Every suffix of the program implements the same entry point at its current heap. -/
def setProgBase (r : RuleInst) (p : Boundary l) : M l Unit := do
  let c ← read
  setShared r
  r.set `γ p.fn.δ
  r.set `γ' p.fn.sourceCtx
  r.set `h c.heap
  r.set `iT p.iT
  r.set `oT p.oT
  r.set `inputRel p.fn.Ri
  r.set `resultRel p.fn.Ro
  r.set `t p.fn.src

def Source.binderName (f : Source) : Name :=
  match f.arity with
  | 0 => `u
  | 1 => if let .lam n .. := f.body then n else `x
  | _ => `args

/-- Name the function reference `self` and reuse the source argument's name. -/
def defNames (f : Source) : Name → Option Name
  | `r => some `self
  | `x | `y | `i => some f.binderName
  | _ => none

/-- Prove each helper body before making the helper available to later bodies. -/
def certifyDefinitions (p : Boundary l) : List (PreparedFunction l) → M l Lean.Expr
  | [] => withTraceNode `Freigen.lift (fun _ => return m!"entry {p.fn.src}") do
    let r ← RuleInst.new ``ProgCert.main
    setProgBase r p
    -- Give the AST input `i` the source name. The source input `y` may be
    -- eliminated when the input relation is equality.
    r.set `hb (← premise certifyBody (← instantiateMVars (← inferType (← r.arg `hb))) p.fn.source.expand
      (rename := fun n => if n == `i then some p.fn.source.binderName else none))
    r.finish
  | fn :: rest => do
    let f := fn.source
    let r ← RuleInst.new ``ProgCert.define
    setProgBase r p
    r.set `δ fn.δ
    r.set `δ' fn.sourceCtx
    setFunctionRelations r fn
    r.set `src fn.src
    -- Read the expected body proposition after fixing the helper's signature.
    -- `premise` opens its binders and calls `certifyBody` on the resulting ExprCert goal.
    let bodyGoal ← instantiateMVars (← inferType (← r.arg `hb))
    let declName ← f.name
    withTraceNode `Freigen.lift (fun _ => return m!"helper {declName}") do
      r.set `hb (← premise certifyBody bodyGoal f.expand (rename := defNames f))
    let name := match declName with
      | .str _ s => Name.mkSimple s
      | .num _ n => Name.mkSimple (toString n)
      | .anonymous => .anonymous
    r.set `hk (← withFunction name fn (certifyDefinitions p rest))
    r.finish

/-- Start with an empty heap and no callable helpers. -/
def certify (plan : ProgramPlan l) : MetaM (CertifiedProgram l) := do
  let proof ← (certifyDefinitions plan.boundary plan.definitions.toList).run plan.context.initial
  return ⟨plan.boundary, ← instantiateMVars proof⟩

end Freigen.Ast.Macro
