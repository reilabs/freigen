module

public import Freigen.Ast.Macro.Prepare

public meta section

/-!
Read the AST from the program certificate and generalize it over the variable type.
Compile the AST so clients can evaluate it. Prove the public theorem about that constant.
-/

namespace Freigen.Ast.Macro

open Lean Meta Elab Command
open Qq

def programAst (ty : Lean.Expr) : MetaM Lean.Expr := do
  let (some ``ProgCert, #[_L, _M, _Γ, _F, _inst, _spec, _γ, _γs, _iT, _oT,
      _input, _result, _heap, ast, _inputRel, _resultRel, _source]) :=
      (ty.getAppFn.constName?, ty.getAppArgs) |
    throwError "lift: expected ProgCert, got{indentExpr ty}"
  return ast

private def programType {l : LiftEnv} (p : Boundary l) (V : l.VarFamily) :=
  q(Program _ $(p.fn.δ) $(p.iT) $(p.oT) $V)

/-- Turn the certified program at `M.V` into `fun {V} => ...` for publication. -/
def generalizeAst {l : LiftEnv} (p : Boundary l) (astSpec : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let family : l.VarFamily := q(Language.Model.V $(l.model))
  -- `kabstract` matches by head symbol. Both forms of `M.V` bind to the same lambda.
  let body ← kabstract astSpec family
  let body ← kabstract body (← unfoldDefinition family)
  let astVal := Lean.mkLambda `V .implicit l.varType body
  let astTy ← withLocalDeclQ `V .implicit l.varType fun V =>
    mkForallFVars #[V] (programType p V)
  if astVal.find? (· == l.model) |>.isSome then
    throwError "lift: internal error, the generated AST depends on the model{indentExpr astVal}"
  if astVal.hasFVar || astTy.hasFVar then
    throwError "lift: internal error, the generated AST depends on the language's \
      parameters{indentExpr astVal}"
  unless (← isTypeCorrect astVal) && (← isDefEq (← inferType astVal) astTy) do
    throwError "lift: internal error, the generated AST does not type-check{indentExpr astVal}"
  if astVal.hasMVar || astTy.hasMVar then
    throwError "lift: unresolved metavariables in the generated AST"
  return (astVal, astTy)

private def publishDecls (name : Name) (session : Session) (program : CertifiedProgram session.liftEnv) :
    Term.TermElabM Unit := do
  let l := session.liftEnv
  let p := program.boundary
  let prf := program.proof
  let astSpec ← programAst (← instantiateMVars (← inferType prf))
  let (astVal, astTy) ← generalizeAst p astSpec
  let astName := name ++ `ast
  -- Exposed, so other modules can unfold the AST, and compiled, so it can be evaluated, e.g. printed.
  let astDecl := Declaration.defnDecl
    { name := astName, levelParams := [], type := astTy, value := astVal
      hints := .regular 0, safety := .safe }
  addDecl astDecl (forceExpose := true)
  compileDecl astDecl
  let thm ← mkRule ``ProgramCert.of_progCert
    [(`L, l.L), (`M, l.model), (`ℓ, l.lift), (`γ, p.fn.δ), (`iT, p.iT), (`oT, p.oT),
     (`Ri, p.fn.Ri), (`Ro, p.fn.Ro), (`p, mkConst astName), (`t, p.fn.src), (`hp, prf)]
  let thmTy ← instantiateMVars (← inferType thm)
  let thm ← mkLambdaFVars (session.params ++ session.assumptions) thm
  let thmTy ← mkForallFVars (session.params ++ session.assumptions) thmTy
  try
    addDecl <| .thmDecl { name := name ++ `cert, levelParams := [], type := thmTy, value := thm }
  catch ex =>
    throwError "lift: internal error, the generated certificate does not check:\n{ex.toMessageData}"

def publish (name : Name) (session : Session) (program : CertifiedProgram session.liftEnv) :
    Term.TermElabM Unit := do
  for n in #[name ++ `ast, name ++ `cert] do
    if (← getEnv).contains n then throwError "lift: declaration `{n}` already exists"
  commitIfNoEx (publishDecls name session program)

end Freigen.Ast.Macro
