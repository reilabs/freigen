module

public import Freiwire.Circuit.Examples.Div
meta import Freiwire.Circuit.Examples.Div

public section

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
    (let v3 bool (bvULt v1 v2))
    (let v4 wire
      (if v3
        (do
          (let v5 (prod (int 32) wire) (pair v1 v0))
          (let v6 (prod (int 32) wire)
            (loop v5
              (fun (v7 (prod (int 32) wire))
                (let v8 (int 32) (fst v7))
                (let v9 wire (snd v7))
                (let v10 wire (op wAdd v9 v9))
                (let v11 unit (op (rangeCheck 8) v10))
                (let v12 bool (lit true))
                (let v13 (prod wire bool) (pair v10 v12))
                (let v14 wire (fst v13))
                (let v15 bool (snd v13))
                (let v16 (int 32) (lit 1))
                (let v17 (int 32) (bvAdd v8 v16))
                (let v18 bool (bvULt v17 v2))
                (let v19 bool (and v15 v18))
                (let v20 (prod (int 32) wire) (pair v17 v14))
                (let v21 (prod (prod (int 32) wire) bool) (pair v20 v19))
                (ret v21))))
          (let v22 wire (snd v6))
          (ret v22))
        (ret v0)))
    (ret v4)))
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
