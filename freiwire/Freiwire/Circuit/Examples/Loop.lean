import Freiwire.Circuit.Examples.Div

open Freigen

/-!
Counted loops in circuits, lifted by the macro: the state is a wire, and the
body performs an operation.
-/

namespace Freiwire.Circuit.Examples.Loop

open Ast Lift

variable {P : Nat} [ctx : Context P]

/-- `x` doubled 8 times, every intermediate value range checked. -/
def srcDoubling (x : ctx.W) : Circuit P ctx.W := do
  let mut w := x
  for _ in (0 : BitVec 32)...<8 do
    w := w + w
    let _ ← Circuit.rangeCheck 8 w
  pure w

lift_program liftedDoubling := srcDoubling via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 8))
    (let f3 (fn (prod (int 32) wire) (prod wire bool))
      (fun (v4 (prod (int 32) wire))
        (let v5 (int 32) (fst v4))
        (let v6 wire (snd v4))
        (let v7 wire (op wAdd v6 v6))
        (let v8 unit (op (rangeCheck 8) v7))
        (let v9 bool (lit true))
        (let v10 (prod wire bool) (pair v7 v9))
        (ret v10)))
    (let v11 bool (bvULt v1 v2))
    (let v12 wire
      (if v11
        (do
          (let v13 (prod (int 32) wire) (pair v1 v0))
          (let v14 (prod (int 32) wire)
            (loop v13
              (fun (v15 (prod (int 32) wire))
                (let v16 (int 32) (fst v15))
                (let v17 (prod wire bool) (app f3 v15))
                (let v18 wire (fst v17))
                (let v19 bool (snd v17))
                (let v20 (int 32) (lit 1))
                (let v21 (int 32) (bvAdd v16 v20))
                (let v22 bool (bvULt v21 v2))
                (let v23 bool (and v19 v22))
                (let v24 (prod (int 32) wire) (pair v21 v18))
                (let v25 (prod (prod (int 32) wire) bool) (pair v24 v23))
                (ret v25))))
          (let v26 wire (snd v14))
          (ret v26))
        (ret v0)))
    (ret v12)))
-/
#guard_msgs in #eval IO.println liftedDoubling.ast.pretty

/-- info: 'Freiwire.Circuit.Examples.Loop.liftedDoubling.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liftedDoubling.cert

/-- A branch without `else`, which returns `()`. -/
def srcCheckIf (x : ctx.W) : Circuit P ctx.W := do
  if true then
    let _ ← Circuit.rangeCheck 8 x
  pure x

lift_program liftedCheckIf := srcCheckIf via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let f1 (fn unit wire) (fun (v2 unit) (ret v0)))
    (let v3 bool (lit true))
    (let v4 wire
      (if v3
        (do
          (let v5 unit (op (rangeCheck 8) v0))
          (let v6 unit (lit ()))
          (let v7 wire (app f1 v6))
          (ret v7))
        (do (let v8 unit (lit ())) (let v9 wire (app f1 v8)) (ret v9))))
    (ret v4)))
-/
#guard_msgs in #eval IO.println liftedCheckIf.ast.pretty

end Freiwire.Circuit.Examples.Loop
