module

public import Freigen.Ast.JoinPoints.Correct
public import Freigen.Ast.JoinPoints.Wf
public import Freigen.Ast.Examples.Macro
meta import Freigen.Ast.JoinPoints.Correct
meta import Freigen.Ast.JoinPoints.Wf
meta import Freigen.Ast.Examples.Macro

public section

/-!
Join-point elimination on lifted programs. Each program is pinned in its
printed form before and after the pass; a closure that is not a join point
is kept.
-/

namespace Freigen.Ast.Examples

/-! ## Translations -/

-- A branch followed by code: `f1` is the join point.
-- Before.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit) (let v3 (int 32) (lit 3)) (ret v3)))
    (let v4 (int 32)
      (if v0
        (do
          (let v5 (int 32) (lit 1))
          (let v6 unit (op print v5))
          (let v7 (int 32) (app f1 v6))
          (ret v7))
        (do
          (let v8 (int 32) (lit 2))
          (let v9 unit (op print v8))
          (let v10 (int 32) (app f1 v9))
          (ret v10))))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedBranch.ast.pretty

-- After.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let v1 unit
      (if v0
        (do (let v2 (int 32) (lit 1)) (let v3 unit (op print v2)) (ret v3))
        (do (let v4 (int 32) (lit 2)) (let v5 unit (op print v4)) (ret v5))))
    (let v6 (int 32) (lit 3))
    (ret v6)))
-/
#guard_msgs in #eval IO.println (Program.joinPoints liftedBranch.ast).pretty

-- Sequential branches, the second inside the first's join point.
-- Before.
/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit)
        (let v3 (int 32)
          (op hint v0
            (block body hint (v4 (int 32))
              (let v5 (int 32) (bvMul v4 v4))
              (ret v5))))
        (let f6 (fn unit (int 32)) (fun (v7 unit) (ret v3)))
        (let v8 (int 32) (lit 100))
        (let v9 bool (bvULt v3 v8))
        (let v10 (int 32)
          (if v9
            (do
              (let v11 unit (op print v3))
              (let v12 (int 32) (app f6 v11))
              (ret v12))
            (do
              (let v13 unit (lit ()))
              (let v14 (int 32) (app f6 v13))
              (ret v14))))
        (ret v10)))
    (let v15 (int 32) (lit 0))
    (let v16 bool (bvEq v0 v15))
    (let v17 (int 32)
      (if v16
        (do
          (let v18 (int 32) (lit 0))
          (let v19 unit (op print v18))
          (let v20 (int 32) (app f1 v19))
          (ret v20))
        (do
          (let v21 unit (op print v0))
          (let v22 (int 32) (app f1 v21))
          (ret v22))))
    (ret v17)))
-/
#guard_msgs in #eval IO.println liftedLog.ast.pretty

-- After.
/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 unit
      (if v2
        (do (let v4 (int 32) (lit 0)) (let v5 unit (op print v4)) (ret v5))
        (do (let v6 unit (op print v0)) (ret v6))))
    (let v7 (int 32)
      (op hint v0
        (block body hint (v8 (int 32)) (let v9 (int 32) (bvMul v8 v8)) (ret v9))))
    (let v10 (int 32) (lit 100))
    (let v11 bool (bvULt v7 v10))
    (let v12 unit
      (if v11
        (do (let v13 unit (op print v7)) (ret v13))
        (do (let v14 unit (lit ())) (ret v14))))
    (ret v7)))
-/
#guard_msgs in #eval IO.println (Program.joinPoints liftedLog.ast).pretty

/-- A branch nested in a branch, followed by code in both. -/
def srcNested (x : BitVec 32) : Src .main (BitVec 32) := do
  if x == 0 then
    if x == 1 then srcPrint 1 else srcPrint 2
    srcPrint 3
  else srcPrint 4
  pure x

lift_program liftedNested := srcNested ops [srcPrint]

-- Before.
/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let f1 (fn unit (int 32)) (fun (v2 unit) (ret v0)))
    (let v3 (int 32) (lit 0))
    (let v4 bool (bvEq v0 v3))
    (let v5 (int 32)
      (if v4
        (do
          (let f6 (fn unit (int 32))
            (fun (v7 unit)
              (let v8 (int 32) (lit 3))
              (let v9 unit (op print v8))
              (let v10 (int 32) (app f1 v9))
              (ret v10)))
          (let v11 (int 32) (lit 1))
          (let v12 bool (bvEq v0 v11))
          (let v13 (int 32)
            (if v12
              (do
                (let v14 (int 32) (lit 1))
                (let v15 unit (op print v14))
                (let v16 (int 32) (app f6 v15))
                (ret v16))
              (do
                (let v17 (int 32) (lit 2))
                (let v18 unit (op print v17))
                (let v19 (int 32) (app f6 v18))
                (ret v19))))
          (ret v13))
        (do
          (let v20 (int 32) (lit 4))
          (let v21 unit (op print v20))
          (let v22 (int 32) (app f1 v21))
          (ret v22))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedNested.ast.pretty

-- After.
/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 unit
      (if v2
        (do
          (let v4 (int 32) (lit 1))
          (let v5 bool (bvEq v0 v4))
          (let v6 unit
            (if v5
              (do
                (let v7 (int 32) (lit 1))
                (let v8 unit (op print v7))
                (ret v8))
              (do
                (let v9 (int 32) (lit 2))
                (let v10 unit (op print v9))
                (ret v10))))
          (let v11 (int 32) (lit 3))
          (let v12 unit (op print v11))
          (ret v12))
        (do (let v13 (int 32) (lit 4)) (let v14 unit (op print v13)) (ret v14))))
    (ret v0)))
-/
#guard_msgs in #eval IO.println (Program.joinPoints liftedNested.ast).pretty

/-! ## Closures that are not join points -/

section
variable {V : language.Tp → Type}

/-- A closure called once in tail position, and once with code after the
call. -/
def twoCalls : Program language Scope.main .bool (.int 32) V :=
  .main fun c =>
    .lam (inp := .unit) (fun _ => .lit (.int 32) 3 .ret) fun f =>
    .lit .unit () fun u =>
    .ite c (.app f u .ret) (.app f u fun r => .builtin (.bv .add 32) h![r, r] .ret) .ret

/-- An early return: one path of the scope returns without calling the
closure. -/
def earlyReturn : Program language Scope.main .bool (.int 32) V :=
  .main fun c =>
    .lam (inp := .unit) (fun _ => .lit (.int 32) 3 .ret) fun f =>
    .lit .unit () fun u =>
    .ite c (.app f u .ret) (.lit (.int 32) 4 .ret) .ret

end

-- Before.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit) (let v3 (int 32) (lit 3)) (ret v3)))
    (let v4 unit (lit ()))
    (let v5 (int 32)
      (if v0
        (do (let v6 (int 32) (app f1 v4)) (ret v6))
        (do
          (let v7 (int 32) (app f1 v4))
          (let v8 (int 32) (bvAdd v7 v7))
          (ret v8))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println twoCalls.pretty

-- After.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit) (let v3 (int 32) (lit 3)) (ret v3)))
    (let v4 unit (lit ()))
    (let v5 (int 32)
      (if v0
        (do (let v6 (int 32) (app f1 v4)) (ret v6))
        (do
          (let v7 (int 32) (app f1 v4))
          (let v8 (int 32) (bvAdd v7 v7))
          (ret v8))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (Program.joinPoints twoCalls).pretty

-- Before.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit) (let v3 (int 32) (lit 3)) (ret v3)))
    (let v4 unit (lit ()))
    (let v5 (int 32)
      (if v0
        (do (let v6 (int 32) (app f1 v4)) (ret v6))
        (do (let v7 (int 32) (lit 4)) (ret v7))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println earlyReturn.pretty

-- After.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit) (let v3 (int 32) (lit 3)) (ret v3)))
    (let v4 unit (lit ()))
    (let v5 (int 32)
      (if v0
        (do (let v6 (int 32) (app f1 v4)) (ret v6))
        (do (let v7 (int 32) (lit 4)) (ret v7))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (Program.joinPoints earlyReturn).pretty

/-! ## Certificates carry over -/

example : Program.Wf liftedBranch.ast := by ast_wf [liftedBranch.ast]

example : ProgramCert (Lift.id language model) (fun _ => .self _)
    (Program.joinPoints liftedBranch.ast) srcBranch :=
  .joinPoints (by ast_wf [liftedBranch.ast]) liftedBranch.cert

example : ProgramCert (Lift.id language model) (fun _ => .self _)
    (Program.joinPoints liftedLog.ast) srcLog :=
  .joinPoints (by ast_wf [liftedLog.ast]) liftedLog.cert

/-- The output is well-formed, so the pass can run again. -/
example : Program.Wf (Program.joinPoints liftedLog.ast) :=
  Program.joinPoints_wf (by ast_wf [liftedLog.ast])

/-- info: 'Freigen.Ast.ProgramCert.joinPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ProgramCert.joinPoints

end Freigen.Ast.Examples
