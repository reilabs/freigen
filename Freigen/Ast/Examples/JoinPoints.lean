import Freigen.Ast.JoinPoints.Correct
import Freigen.Ast.JoinPoints.Wf
import Freigen.Ast.Examples.Macro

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
    (let f1 (fun (v2 unit) (let v3 (lit (int 32) 3)) (ret v3)))
    (let v4
      (if v0
        (do
          (let v5 (lit (int 32) 1))
          (let v6 (op print v5))
          (let v7 (app f1 v6))
          (ret v7))
        (do
          (let v8 (lit (int 32) 2))
          (let v9 (op print v8))
          (let v10 (app f1 v9))
          (ret v10))))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedBranch.ast.pretty

-- After.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let v1
      (if v0
        (do (let v2 (lit (int 32) 1)) (let v3 (op print v2)) (ret v3))
        (do (let v4 (lit (int 32) 2)) (let v5 (op print v4)) (ret v5))))
    (let v6 (lit (int 32) 3))
    (ret v6)))
-/
#guard_msgs in #eval IO.println (Program.joinPoints liftedBranch.ast).pretty

-- Sequential branches, the second inside the first's join point.
-- Before.
/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let f1
      (fun (v2 unit)
        (let v3
          (op hint v0
            (block body (v4)
              (let v5 (Cast 64 v4))
              (let v6 (Cast 64 v4))
              (let v7 (UMul v5 v6))
              (let v8 (Cast 32 v7))
              (ret v8))))
        (let f9 (fun (v10 unit) (ret v3)))
        (let v11 (lit (int 32) 100))
        (let v12 (ULt v3 v11))
        (let v13
          (if v12
            (do (let v14 (op print v3)) (let v15 (app f9 v14)) (ret v15))
            (do (let v16 (lit unit ())) (let v17 (app f9 v16)) (ret v17))))
        (ret v13)))
    (let v18 (lit (int 32) 0))
    (let v19 (Eq v0 v18))
    (let v20
      (if v19
        (do
          (let v21 (lit (int 32) 0))
          (let v22 (op print v21))
          (let v23 (app f1 v22))
          (ret v23))
        (do (let v24 (op print v0)) (let v25 (app f1 v24)) (ret v25))))
    (ret v20)))
-/
#guard_msgs in #eval IO.println liftedLog.ast.pretty

-- After.
/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (lit (int 32) 0))
    (let v2 (Eq v0 v1))
    (let v3
      (if v2
        (do (let v4 (lit (int 32) 0)) (let v5 (op print v4)) (ret v5))
        (do (let v6 (op print v0)) (ret v6))))
    (let v7
      (op hint v0
        (block body (v8)
          (let v9 (Cast 64 v8))
          (let v10 (Cast 64 v8))
          (let v11 (UMul v9 v10))
          (let v12 (Cast 32 v11))
          (ret v12))))
    (let v13 (lit (int 32) 100))
    (let v14 (ULt v7 v13))
    (let v15
      (if v14
        (do (let v16 (op print v7)) (ret v16))
        (do (let v17 (lit unit ())) (ret v17))))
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
    (let f1 (fun (v2 unit) (ret v0)))
    (let v3 (lit (int 32) 0))
    (let v4 (Eq v0 v3))
    (let v5
      (if v4
        (do
          (let f6
            (fun (v7 unit)
              (let v8 (lit (int 32) 3))
              (let v9 (op print v8))
              (let v10 (app f1 v9))
              (ret v10)))
          (let v11 (lit (int 32) 1))
          (let v12 (Eq v0 v11))
          (let v13
            (if v12
              (do
                (let v14 (lit (int 32) 1))
                (let v15 (op print v14))
                (let v16 (app f6 v15))
                (ret v16))
              (do
                (let v17 (lit (int 32) 2))
                (let v18 (op print v17))
                (let v19 (app f6 v18))
                (ret v19))))
          (ret v13))
        (do
          (let v20 (lit (int 32) 4))
          (let v21 (op print v20))
          (let v22 (app f1 v21))
          (ret v22))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println liftedNested.ast.pretty

-- After.
/--
info: (program
  (main main (v0 (int 32)) (int 32)
    (let v1 (lit (int 32) 0))
    (let v2 (Eq v0 v1))
    (let v3
      (if v2
        (do
          (let v4 (lit (int 32) 1))
          (let v5 (Eq v0 v4))
          (let v6
            (if v5
              (do (let v7 (lit (int 32) 1)) (let v8 (op print v7)) (ret v8))
              (do (let v9 (lit (int 32) 2)) (let v10 (op print v9)) (ret v10))))
          (let v11 (lit (int 32) 3))
          (let v12 (op print v11))
          (ret v12))
        (do (let v13 (lit (int 32) 4)) (let v14 (op print v13)) (ret v14))))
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
    .ite c (.app f u .ret) (.app f u fun r => .builtin (.arith .uAdd 32) h![r, r] .ret) .ret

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
    (let f1 (fun (v2 unit) (let v3 (lit (int 32) 3)) (ret v3)))
    (let v4 (lit unit ()))
    (let v5
      (if v0
        (do (let v6 (app f1 v4)) (ret v6))
        (do (let v7 (app f1 v4)) (let v8 (UAdd v7 v7)) (ret v8))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println twoCalls.pretty

-- After.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fun (v2 unit) (let v3 (lit (int 32) 3)) (ret v3)))
    (let v4 (lit unit ()))
    (let v5
      (if v0
        (do (let v6 (app f1 v4)) (ret v6))
        (do (let v7 (app f1 v4)) (let v8 (UAdd v7 v7)) (ret v8))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (Program.joinPoints twoCalls).pretty

-- Before.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fun (v2 unit) (let v3 (lit (int 32) 3)) (ret v3)))
    (let v4 (lit unit ()))
    (let v5
      (if v0
        (do (let v6 (app f1 v4)) (ret v6))
        (do (let v7 (lit (int 32) 4)) (ret v7))))
    (ret v5)))
-/
#guard_msgs in #eval IO.println earlyReturn.pretty

-- After.
/--
info: (program
  (main main (v0 bool) (int 32)
    (let f1 (fun (v2 unit) (let v3 (lit (int 32) 3)) (ret v3)))
    (let v4 (lit unit ()))
    (let v5
      (if v0
        (do (let v6 (app f1 v4)) (ret v6))
        (do (let v7 (lit (int 32) 4)) (ret v7))))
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
