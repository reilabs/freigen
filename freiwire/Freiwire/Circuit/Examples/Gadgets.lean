module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

-- The context is abstract: the circuits hold in every one.
set_option linter.concreteInstances false

open Freigen

/-!
Small circuits whose printed programs are the Rust crate's `freiwire`
fixtures (`rust/fixtures/freiwire`), for backends to test against. The field
gadgets assume a native prime (`[Prime]`), which their certificates are
stated under; the integer one is portable.
-/

namespace Freiwire.Circuit.Examples.Gadgets

open Ast Lift

variable [ctx : Context]

section Field

variable [Prime]

/-- `x³ + 5x`: the powers computed in a hint and checked by two products. -/
def srcCube (x : NF) : Circuit NF := do
  let ys ← hint do
    let v ← readF x
    pure (v * v, v * v * v)
  let _ ← assertEqF ys.1 (x * x)
  let _ ← assertEqF ys.2 (ys.1 * x)
  pure (ys.2 + 5 * x)

lift_program liftedCube := srcCube via lift

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 unit (lit ()))
    (let v2 (prod fwire fwire)
      (op (hint (prod fwire fwire)) v1
        (block body hint (v3 unit)
          (let v4 field (op readF v0))
          (let v5 field (op fMul v4 v4))
          (let v6 field (op fMul v4 v4))
          (let v7 field (op fMul v6 v4))
          (let v8 (prod field field) (pair v5 v7))
          (ret v8))))
    (let v9 fwire (fst v2))
    (let v10 fwire (op nfMul v0 v0))
    (let v11 (prod fwire fwire) (pair v9 v10))
    (let v12 unit (op assertEqF v11))
    (let v13 fwire (snd v2))
    (let v14 fwire (fst v2))
    (let v15 fwire (op nfMul v14 v0))
    (let v16 (prod fwire fwire) (pair v13 v15))
    (let v17 unit (op assertEqF v16))
    (let v18 fwire (snd v2))
    (let v19 fwire (op (constNF 5)))
    (let v20 fwire (op nfMul v19 v0))
    (let v21 fwire (op nfAdd v18 v20))
    (ret v21)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedCube.ast)

/--
info: 'Freiwire.Circuit.Examples.Gadgets.liftedCube.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedCube.cert

/-- `b ? x : y` for a boolean `b`, as `y + b * (x - y)`. -/
def srcSelect (bxy : NF × NF × NF) : Circuit NF := do
  let b := bxy.1
  let _ ← assertEqF (b * b) b
  pure (bxy.2.2 + b * (bxy.2.1 - bxy.2.2))

lift_program liftedSelect := srcSelect via lift

/--
info: (program
  (main constraint (v0 (prod fwire (prod fwire fwire))) fwire
    (let v1 fwire (fst v0))
    (let v2 fwire (op nfMul v1 v1))
    (let v3 (prod fwire fwire) (pair v2 v1))
    (let v4 unit (op assertEqF v3))
    (let v5 (prod fwire fwire) (snd v0))
    (let v6 fwire (snd v5))
    (let v7 (prod fwire fwire) (snd v0))
    (let v8 fwire (fst v7))
    (let v9 fwire (op nfSub v8 v6))
    (let v10 fwire (op nfMul v1 v9))
    (let v11 fwire (op nfAdd v6 v10))
    (ret v11)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedSelect.ast)

/--
info: 'Freiwire.Circuit.Examples.Gadgets.liftedSelect.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSelect.cert

/-- `x = 0 ? 1 : 0`: the hint gives `x⁻¹` and the result `r`, and
`x * x⁻¹ = 1 - r` and `x * r = 0` pin `r` down. -/
def srcIsZero (x : NF) : Circuit NF := do
  let ys ← hint do
    let v ← readF x
    pure (v⁻¹, 1 - v * v⁻¹)
  let _ ← assertEqF (x * ys.1) (1 - ys.2)
  let _ ← assertEqF (x * ys.2) 0
  pure ys.2

lift_program liftedIsZero := srcIsZero via lift

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 unit (lit ()))
    (let v2 (prod fwire fwire)
      (op (hint (prod fwire fwire)) v1
        (block body hint (v3 unit)
          (let v4 field (op readF v0))
          (let v5 field (op fInv v4))
          (let v6 field (op (fLit 1)))
          (let v7 field (op fInv v4))
          (let v8 field (op fMul v4 v7))
          (let v9 field (op fSub v6 v8))
          (let v10 (prod field field) (pair v5 v9))
          (ret v10))))
    (let v11 fwire (fst v2))
    (let v12 fwire (op nfMul v0 v11))
    (let v13 fwire (op (constNF 1)))
    (let v14 fwire (snd v2))
    (let v15 fwire (op nfSub v13 v14))
    (let v16 (prod fwire fwire) (pair v12 v15))
    (let v17 unit (op assertEqF v16))
    (let v18 fwire (snd v2))
    (let v19 fwire (op nfMul v0 v18))
    (let v20 fwire (op (constNF 0)))
    (let v21 (prod fwire fwire) (pair v19 v20))
    (let v22 unit (op assertEqF v21))
    (let v23 fwire (snd v2))
    (ret v23)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedIsZero.ast)

/--
info: 'Freiwire.Circuit.Examples.Gadgets.liftedIsZero.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedIsZero.cert

/-- `x ^ 8`, by squaring three times. -/
def srcPow8 (x : NF) : Circuit NF := do
  let mut w := x
  for _ in (0 : BitVec 32)...<3 do
    w := w * w
  pure w

lift_program liftedPow8 := srcPow8 via lift

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 3))
    (let v3 bool (bvULt v1 v2))
    (let v4 fwire
      (if v3
        (do
          (let v5 (prod (int 32) fwire) (pair v1 v0))
          (let v6 (prod (int 32) fwire)
            (loop v5
              (fun (v7 (prod (int 32) fwire))
                (let v8 (int 32) (fst v7))
                (let v9 fwire (snd v7))
                (let v10 fwire (op nfMul v9 v9))
                (let v11 bool (lit true))
                (let v12 (prod fwire bool) (pair v10 v11))
                (let v13 fwire (fst v12))
                (let v14 bool (snd v12))
                (let v15 (int 32) (lit 1))
                (let v16 (int 32) (bvAdd v8 v15))
                (let v17 bool (bvULt v16 v2))
                (let v18 bool (and v14 v17))
                (let v19 (prod (int 32) fwire) (pair v16 v13))
                (let v20 (prod (prod (int 32) fwire) bool) (pair v19 v18))
                (ret v20))))
          (let v21 fwire (snd v6))
          (ret v21))
        (ret v0)))
    (ret v4)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedPow8.ast)

/--
info: 'Freiwire.Circuit.Examples.Gadgets.liftedPow8.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedPow8.cert

end Field

/-- The sum of two bytes, which fits in 9 bits: each operand is range checked
to a byte, and the sum is wrapping, which cannot wrap. -/
def srcByteSum (xy : WI 16 × WI 16) : Circuit (WI 9) := do
  let a ← WI.narrow 8 xy.1
  let b ← WI.narrow 8 xy.2
  pure (WI.setWidth 9 a.val + WI.setWidth 9 b.val)

lift_program liftedByteSum := srcByteSum via lift

/--
info: (program
  (main constraint (v0 (prod (wint 16) (wint 16))) (wint 9)
    (let v1 (wint 16) (fst v0))
    (let v2 (wint 8) (op (checked (narrow 16 8)) v1))
    (let v3 (wint 16) (snd v0))
    (let v4 (wint 8) (op (checked (narrow 16 8)) v3))
    (let v5 (wint 9) (op (setWidth 8 9) v2))
    (let v6 (wint 9) (op (setWidth 8 9) v4))
    (let v7 (wint 9) (op (add 9) v5 v6))
    (ret v7)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedByteSum.ast)

/--
info: 'Freiwire.Circuit.Examples.Gadgets.liftedByteSum.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedByteSum.cert

end Freiwire.Circuit.Examples.Gadgets
