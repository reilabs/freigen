module

public import Freigen.Ast.Macro.Translate
public import Freigen.Ast.Macro.Output

public meta section

/-!
`lift_program` reads an elaborated Lean definition and produces an AST and a certificate.
Discover opens the source definitions. Prepare computes their signatures.
Translate builds the proof. Output extracts the AST and publishes both declarations.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command

syntax liftVia := &" via " ident
syntax liftUsing := " using " "[" ident,* "]"
syntax liftOps := &" ops " "[" ident,* "]"

/-- `lift_program foo := src [via ℓ] [using [helpers…]] [ops [wrappers…]]`
produces `foo.ast` and its certificate `foo.cert`. Omitting `via` applies
`Lift.id` to the language and model of `src`. An explicit lift quantifies over
its parameters. List helpers in `using` with callees first.

Entry points, helpers and local computations may take several independent
explicit arguments. Calls stay curried in Lean. The AST and certificate
use one right-nested product, so `f a b c` has certificate source
`fun p => f p.1 p.2.1 p.2.2`. A constant helper takes unit in the AST. -/
syntax (name := liftProgramCmd)
  "lift_program " ident " := " ident (liftVia)? (liftUsing)? (liftOps)? : command

private def resolveNames (ids : Option (Syntax.TSepArray `ident ",")) :
    Term.TermElabM (Array Name) := do
  let some ids := ids | return #[]
  ids.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i

elab_rules : command
  | `(lift_program $n := $e $[via $via]? $[using [$usingIds,*]]? $[ops [$ops,*]]?) => do
    let ns ← getCurrNamespace
    liftTermElabM do
      let entry ← realizeGlobalConstNoOverloadWithInfo e
      let helpers ← resolveNames usingIds
      let wrappers ← resolveNames ops
      let lift ← via.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
      let req : Request := { output := ns ++ n.getId, entry, lift, helpers, wrappers }
      withTraceNode `Freigen.lift (fun _ => return m!"lift_program {req.output}") do
        withSession req fun session => do
          let plan ← withTraceNode `Freigen.lift (fun _ => return m!"prepare") (prepare session)
          let program ← withTraceNode `Freigen.lift (fun _ => return m!"certify") (certify plan)
          withTraceNode `Freigen.lift (fun _ => return m!"publish") do
            publish req.output session program

end Freigen.Ast.Macro
