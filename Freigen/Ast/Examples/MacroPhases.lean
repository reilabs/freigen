module

import Freigen.Ast.Examples.Cert
meta import Freigen.Ast.Examples.Cert
meta import Freigen.Ast.Macro

/-!
Test phase boundaries that the printed AST does not show.
-/

namespace Freigen.Ast.Examples.MacroPhases

open Lean Meta Elab Command Freigen.Ast.Macro

def inc (x : BitVec 32) : Src .main (BitVec 32) := pure (x + 1)
def first (x : BitVec 32) : Src .main (BitVec 32) := inc x
def twice (x : BitVec 32) : Src .main (BitVec 32) := inc x >>= inc

-- Shadowing changes the lookup key but preserves the binder name.
run_cmd liftTermElabM do
  let body := mkConst ``inc
  let type ← inferType body
  withLocalDeclD `inc type fun x => withLocalDeclD `inc type fun y => do
    let a ← Source.ofExpr x body
    let b ← Source.ofExpr y body
    unless (← a.name) == `inc && (← b.name) == `inc && a.key != b.key do
      throwError "incorrect local function identity"

-- Each local lambda shadows the previous binding and captures earlier values.
def scopedCalls (x : BitVec 32) : Src .main (BitVec 32) := do
  let a ← inc x
  let inc := fun (y : BitVec 32) => (pure (a + y) : Src .main (BitVec 32))
  let b ← inc x
  let inc := fun (z : BitVec 32) => inc (z * x)
  inc b
lift_program liftedScoped := scopedCalls using [inc]

/--
info: (program
  (define f0 main (v1 (int 32)) (int 32)
    (let v2 (int 32) (lit 1))
    (let v3 (int 32) (bvAdd v1 v2))
    (ret v3))
  (main main (v4 (int 32)) (int 32)
    (let v5 (int 32) (app f0 v4))
    (let f6 (fn (int 32) (int 32))
      (fun (v7 (int 32)) (let v8 (int 32) (bvAdd v5 v7)) (ret v8)))
    (let v9 (int 32) (app f6 v4))
    (let f10 (fn (int 32) (int 32))
      (fun (v11 (int 32))
        (let v12 (int 32) (bvMul v11 v4))
        (let v13 (int 32) (app f6 v12))
        (ret v13)))
    (let v14 (int 32) (app f10 v9))
    (ret v14)))
-/
#guard_msgs in #eval IO.println liftedScoped.ast.pretty

-- Discovery accepts an alias for a lift.
def testLift : Lift language model := Lift.id language model

-- Equal hypothesis types still occupy distinct entry argument positions.
def needsProof {n : Nat} {_h : n = 7} (x : BitVec 32) : Src .main (BitVec 32) := pure x
def twoProofs {_a _b : 7 = (7 : Nat)} (x : BitVec 32) : Src .main (BitVec 32) :=
  needsProof (_h := _b) x

run_cmd liftTermElabM do
  let req : Request := ⟨`proofs, ``twoProofs, some ``testLift, #[``needsProof], #[]⟩
  withSession req fun session => do
    let #[a, b] := session.assumptions | throwError "expected two hypotheses"
    unless session.main.app.getAppArgs == #[a, b] do
      throwError "entry arguments lost their binder positions"
    let #[helper] := session.definitions | throwError "expected one helper"
    let #[n, proof] := helper.app.getAppArgs | throwError "expected two helper arguments"
    unless proof == a && !n.hasExprMVar && (← isDefEq n (mkNatLit 7)) do
      throwError "helper did not infer n from the first matching proof"
    for src in #[session.main, helper] do
      src.app.check
      src.body.check

-- Empty clauses have the same meaning as omitted clauses.
lift_program implicitLists := inc
lift_program emptyLists := inc using [] ops []
example : @emptyLists.ast = @implicitLists.ast := rfl

def one : BitVec 32 := 1
def fromUnit (_ : Unit) : BitVec 32 := 1
def readOne : Src .main (BitVec 32) := do
  srcPrint one
  pure one

def both (u : Unit) : Src .main (BitVec 32) := pure (one + fromUnit u)
lift_program liftedBoth := both using [one, fromUnit]

-- Constants and explicit unit arguments have different call syntax.
run_cmd liftTermElabM do
  let effects := mkApp2 (mkConst ``Language.denote) (mkConst ``language) (mkConst ``model)
  let sources ← discoverHelpers #[``one, ``fromUnit, ``readOne, ``inc] effects #[]
  let shapes := sources.map fun f => (f.arity, f.context.isSome)
  unless shapes == #[(0, false), (1, false), (0, true), (1, true)] do
    throwError "incorrect source classification"
  for f in sources do
    f.app.check
    f.body.check
    f.inputType.check
    f.resultFamily.check
    let .lam _ τ result _ := f.resultFamily | throwError "expected a result family"
    unless τ == f.inputType && (← isDefEq result (← inferType (mkConst ``one))) do
      throwError "wrong result family for {← f.name}"

/-- error: lift: `Freigen.Ast.Examples.MacroPhases.readOne` must take at least one argument -/
#guard_msgs in lift_program noArgument := readOne

-- Naming the unspecialized lift leaves both L and M universally quantified.
/--
error: lift: `Freigen.Ast.Examples.MacroPhases.inc` is not over the language's effects
  language.denote model
-/
#guard_msgs in lift_program unspecialized := inc via Lift.id

-- The same nullary helper appears in bind and tail position.
def readTwice (_ : Unit) : Src .main (BitVec 32) := do
  let _ ← readOne
  readOne

-- set_option trace.Freigen.lift true in
lift_program liftedReads := readTwice using [one, readOne] ops [srcPrint]
-- The default and an explicitly specialized lift produce the same AST.
attribute [local lift_rule testLift] ExprCert.op_eq ExprCert.op_eq_tail
lift_program explicitReads := readTwice via testLift using [one, readOne] ops [srcPrint]
example : @explicitReads.ast = @liftedReads.ast := rfl

/--
info: (program
  (define f0 main (v1 unit) (int 32) (let v2 (int 32) (lit 1)) (ret v2))
  (define f3 main (v4 unit) (int 32)
    (let v5 unit (lit ()))
    (let v6 (int 32) (app f0 v5))
    (let v7 unit (op print v6))
    (ret v6))
  (main main (v8 unit) (int 32)
    (let v9 unit (lit ()))
    (let v10 (int 32) (app f3 v9))
    (let v11 unit (lit ()))
    (let v12 (int 32) (app f3 v11))
    (ret v12)))
-/
#guard_msgs in #eval IO.println liftedReads.ast.pretty

-- The proof depends on the argument. Only the data field reaches the AST.
structure Echo (x : BitVec 32) where
  val : BitVec 32
  eq : val = x

def echo (x : BitVec 32) : Echo x := ⟨x, rfl⟩
def returnEcho (x : BitVec 32) : Src .main (Echo x) := pure ⟨x, rfl⟩

lift_program liftedReturnEcho := returnEcho

example : ProgramCert (Lift.id language model) Eq
    (fun x v (a : Echo x) => v = a.val) liftedReturnEcho.ast returnEcho :=
  liftedReturnEcho.cert

def useEcho (x : BitVec 32) : Src .main (BitVec 32) := pure (echo x).val

lift_program liftedEcho := useEcho using [echo]

/--
info: (program
  (define f0 main (v1 (int 32)) (int 32) (ret v1))
  (main main (v2 (int 32)) (int 32) (let v3 (int 32) (app f0 v2)) (ret v3)))
-/
#guard_msgs in #eval IO.println liftedEcho.ast.pretty

-- Only explicit arguments become fields. The result can mention either field.
def echoSum {_h : 7 = (7 : Nat)} (x y : BitVec 32) : Src .main (Echo (x + y)) :=
  pure ⟨x + y, rfl⟩

def sumViaHelper {_h : 7 = (7 : Nat)} (x y : BitVec 32) : Src .main (Echo (x + y)) :=
  echoSum (_h := _h) x y

lift_program liftedSum := sumViaHelper via testLift using [echoSum]

run_cmd liftTermElabM do
  let req : Request := ⟨`sum, ``sumViaHelper, some ``testLift, #[``echoSum], #[]⟩
  withSession req fun session => do
    for f in session.definitions.push session.main do
      unless f.arity == 2 && f.app.getAppNumArgs == 1 do
        throwError "expected one implicit parameter and two fields"
      f.resultFamily.check
      Meta.check (← f.unary f.app)
      Meta.check (← f.unary f.body)

-- An existing product stays one argument, even in a heterogeneous telescope.
def chooseField (p : BitVec 32 × Bool) (_ : Unit) (x : BitVec 32) (_ : Bool) :
    Src .main (BitVec 32) := pure (p.1 - x)

def useFields (x : BitVec 32) : Src .main (BitVec 32) :=
  chooseField (x, true) () 2 false

lift_program liftedFields := useFields using [chooseField]

def dependentInput (x : BitVec 32) (_y : BitVec x.toNat) : Src .main (BitVec 32) := pure x
/-- error: lift: type of argument `_y` depends on an earlier argument -/
#guard_msgs in lift_program badInput := dependentInput

def varyingContext (x : BitVec 32) (c : Bool) :
    Src (if c then .main else .hint) (BitVec 32) := pure x
/-- error: lift: the effects or context of `Freigen.Ast.Examples.MacroPhases.varyingContext` depend on its argument -/
#guard_msgs in lift_program badContext := varyingContext

def variableWidth (x : BitVec 32) : BitVec x.toNat := 0

/--
error: lift: the AST type of
  BitVec x.toNat
depends on the argument
-/
#guard_msgs in lift_program badWidth := twice using [variableWidth]

-- A helper may run in a different context of the same effect family.
def hintInc (x : BitVec 32) : Src .hint (BitVec 32) := pure (x + 1)
def useHint (x : BitVec 32) : Src .main (BitVec 32) := srcHint x hintInc

lift_program liftedHint := useHint using [hintInc] ops [srcHint]

def foreignHelper (x : BitVec 32) : Free Eff.NoEff.{0,0} Examples.Scope.main (BitVec 32) := pure x

/--
error: lift: `Freigen.Ast.Examples.MacroPhases.foreignHelper` is not over the language's effects
  Eff.NoEff
-/
#guard_msgs in lift_program wrongEffects := inc using [foreignHelper]

/-- error: lift: helper `inc` is not in scope, list callees first in `using` -/
#guard_msgs in lift_program wrongOrder := twice using [first, inc]

-- Check the argument positions used by the ExprCert decoder.
run_cmd liftTermElabM do
  let r ← RuleInst.new ``ExprCert.ret
  r.term.check
  let a ← exprConclusion r.concl
  a.spec.check
  a.heap.check
  a.ast.check
  a.relation.check
  a.source.check
  let annotated := mkApp (.mdata {} r.concl.appFn!) a.source
  if (exprConclusion? annotated).isSome then throwError "decoded an annotated head"

-- Rebuilding an exit preserves the original monad and loop constructor.
open scoped Qq in
run_cmd liftTermElabM do
  let checkExit (kind : Exit) (term : Lean.Expr) : MetaM Unit := do
    let .exit actual value put ← parseSource term | throwError "expected exit"
    unless actual == kind && put value == term do throwError "parser changed the exit"
  checkExit .ret q(pure () : Id Unit)
  checkExit .yield q(pure (ForInStep.yield ()) : Id (ForInStep Unit))
  checkExit .done q(pure (ForInStep.done ()) : Id (ForInStep Unit))

open scoped Qq in
run_cmd liftTermElabM do
  let req : Request := ⟨`testOutput, ``twice, none, #[``inc], #[]⟩
  withSession req fun session => do
    -- Check the quoted types against the elaborated declarations.
    session.liftEnv.lift.check
    session.effects.check
    session.main.app.check
    session.main.body.check
    session.main.resultFamily.check
    -- An eta-reduced continuation must stay a function name.
    lambdaTelescope session.main.body fun _ body => do
      let .bind action cont put ← parseSource body | throwError "expected bind"
      unless cont.isConstOf ``inc && put action == body do
        throwError "parser changed the bind"
      -- The parser strips outer metadata only. An annotated head stays opaque.
      let annotated := mkApp (.mdata {} body.appFn!) cont
      let .tail original ← parseSource annotated | throwError "matched through metadata"
      unless original == annotated do throwError "changed an annotated call"
      let .tail _ ← parseSource body.appFn! | throwError "matched a partial bind"
      let .tail _ ← parseSource (mkApp body action) | throwError "matched an overapplied bind"

    let plan ← prepare session
    plan.boundary.fn.src.check
    plan.boundary.inputData.check
    plan.boundary.outputData.check
    plan.boundary.fn.Ri.check
    plan.boundary.fn.Ro.check
    plan.context.initial.heap.check
    for fn in plan.definitions do
      fn.src.check
      fn.Ri.check
      fn.Ro.check
    -- Only a definitional packing can be reused without its proof.
    (show M session.liftEnv Unit from do
      withLocalDeclD `x q(BitVec 32) fun x =>
        withLocalDeclD `v q(BitVec 32) fun v => do
        withLocalDeclD `h (← mkEq v x) fun h =>
        withRep { source := x, target := v, proof := some h } do
          if (← read).hasPackings then throwError "expected no definitional packing"
          withLetDecl `y q(BitVec 32) x fun y =>
            withRep { source := x, target := y } do
              unless (← findRep? x) == some y do throwError "expected the let-bound atom"
              let .ok proof ← represent (← mkEq v x) | throwError "missing representation proof"
              unless proof == h do throwError "expected the recorded equality"
    ).run plan.context.initial

    -- Failed matches and suspended matches must both undo assignments.
    (show M session.liftEnv Unit from do
      let hole ← mkFreshExprMVar (mkConst ``Nat)
      for result in [none, some (Step.bindFirst (mkNatLit 0) (.source id))] do
        discard <| tryCandidate do
          hole.mvarId!.assign (mkNatLit 1)
          return result
        if ← hole.mvarId!.isAssigned then throwError "candidate leaked an assignment"
    ).run plan.context.initial

    let malformed ← observing? (programAst (mkConst ``Nat))
    if malformed.isSome then throwError "accepted a non-certificate"
    withLocalDeclD `x (mkConst ``Nat) fun x => do
      let escaped ← observing? (generalizeAst plan.boundary x)
      if escaped.isSome then throwError "accepted a free local in the AST"

    let program ← certify plan
    -- The outer constructor and its body may spell the variable family differently.
    let ast ← programAst (← instantiateMVars (← inferType program.proof))
    let family ← mkAppM ``Language.Model.V #[session.liftEnv.model]
    let unfolded ← unfoldDefinition family
    let mixed := ast.updateApp! ast.appFn! (ast.appArg!.replace fun e =>
      if e == family then some unfolded else none)
    unless mixed != ast do throwError "expected model values in the program body"
    let (poly, _) ← generalizeAst plan.boundary mixed
    unless ← isDefEq (mkApp poly family) ast do throwError "generalization changed the program"

    -- A wrong source breaks theorem construction after the AST has been added.
    let bad := { program with boundary := { program.boundary with fn := { program.boundary.fn with src := mkConst ``Nat } } }
    let failed ← try
      publish req.output session bad
      pure false
    catch _ => pure true
    unless failed do throwError "accepted the wrong source"
    for n in [`testOutput.ast, `testOutput.cert] do
      if (← getEnv).contains n then throwError "failed publication left {n} in scope"

    -- Retrying with the correct source must succeed under the same name.
    publish req.output session program

end Freigen.Ast.Examples.MacroPhases
