module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

set_option linter.concreteInstances false

open Freigen

/-!
Counted loops in circuits, lifted by the macro: the state is a witness, and
the body performs an operation.
-/

namespace Freiwire.Circuit.Examples.Loop

open Ast Lift

variable [ctx : Context]

/-- `x` doubled 8 times, every intermediate value range checked. -/
def srcDoubling (x : WI 16) : Circuit (WI 16) := do
  let mut w := x
  for _ in (0 : BitVec 32)...<8 do
    w := w + w
    let _ ← WI.narrow 8 w
  pure w

lift_program liftedDoubling := srcDoubling via lift

/--
info: (program
  (main constraint (v0 (wint 16)) (wint 16)
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 8))
    (let v3 bool (bvULt v1 v2))
    (let v4 (wint 16)
      (if v3
        (do
          (let v5 (prod (int 32) (wint 16)) (pair v1 v0))
          (let v6 (prod (int 32) (wint 16))
            (loop v5
              (fun (v7 (prod (int 32) (wint 16)))
                (let v8 (int 32) (fst v7))
                (let v9 (wint 16) (snd v7))
                (let v10 (wint 16) (op (add 16) v9 v9))
                (let v11 (wint 8) (op (checked (narrow 16 8)) v10))
                (let v12 bool (lit true))
                (let v13 (prod (wint 16) bool) (pair v10 v12))
                (let v14 (wint 16) (fst v13))
                (let v15 bool (snd v13))
                (let v16 (int 32) (lit 1))
                (let v17 (int 32) (bvAdd v8 v16))
                (let v18 bool (bvULt v17 v2))
                (let v19 bool (and v15 v18))
                (let v20 (prod (int 32) (wint 16)) (pair v17 v14))
                (let v21 (prod (prod (int 32) (wint 16)) bool) (pair v20 v19))
                (ret v21))))
          (let v22 (wint 16) (snd v6))
          (ret v22))
        (ret v0)))
    (ret v4)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedDoubling.ast)

/--
info: 'Freiwire.Circuit.Examples.Loop.liftedDoubling.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedDoubling.cert

/-- A branch without `else`, which returns `()`. -/
def srcCheckIf (x : WI 16) : Circuit (WI 16) := do
  if true then
    let _ ← WI.narrow 8 x
  pure x

lift_program liftedCheckIf := srcCheckIf via lift

/--
info: (program
  (main constraint (v0 (wint 16)) (wint 16)
    (let v1 bool (lit true))
    (let v2 unit
      (if v1
        (do
          (let v3 (wint 8) (op (checked (narrow 16 8)) v0))
          (let v4 unit (lit ()))
          (ret v4))
        (do (let v5 unit (lit ())) (ret v5))))
    (ret v0)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedCheckIf.ast)

end Freiwire.Circuit.Examples.Loop
