module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

open Freigen

/-!
Small circuits whose printed programs are the Rust crate's `freiwire`
fixtures (`rust/fixtures/freiwire`), for backends to test against.
-/

namespace Freiwire.Circuit.Examples.Gadgets

open Ast Lift

variable {P : Nat} [ctx : Context P]

/-- `x³ + 5x`: the powers computed in a hint and checked by two products. -/
def srcCube (x : ctx.W) : Circuit P ctx.W := do
  let ys ← Circuit.hint #v[x] fun ins => do
    let x2 := ins[0] * ins[0]
    pure #v[x2, x2 * ins[0]]
  let _ ← Circuit.assertR1C x x ys[0]
  let _ ← Circuit.assertR1C ys[0] x ys[1]
  pure (ys[1] + 5 • x)

lift_program liftedCube := srcCube via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (vec 1 wire) (vecLit v0))
    (let v2 (vec 2 wire)
      (op (hint 1 2) v1
        (block body hint (v3 (vec 1 field))
          (let v4 (int 32) (lit 0))
          (let v5 field (vecGet v3 v4))
          (let v6 field (op fMul v5 v5))
          (let v7 (int 32) (lit 0))
          (let v8 field (vecGet v3 v7))
          (let v9 field (op fMul v6 v8))
          (let v10 (vec 2 field) (vecLit v6 v9))
          (ret v10))))
    (let v11 (int 32) (lit 0))
    (let v12 wire (vecGet v2 v11))
    (let v13 (prod wire wire) (pair v0 v12))
    (let v14 (prod wire (prod wire wire)) (pair v0 v13))
    (let v15 unit (op assertR1C v14))
    (let v16 (int 32) (lit 0))
    (let v17 wire (vecGet v2 v16))
    (let v18 (int 32) (lit 1))
    (let v19 wire (vecGet v2 v18))
    (let v20 (prod wire wire) (pair v0 v19))
    (let v21 (prod wire (prod wire wire)) (pair v17 v20))
    (let v22 unit (op assertR1C v21))
    (let v23 (int 32) (lit 1))
    (let v24 wire (vecGet v2 v23))
    (let v25 field (op (fLit 5)))
    (let v26 wire (op wScale v25 v0))
    (let v27 wire (op wAdd v24 v26))
    (ret v27)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedCube.ast)

/-- `b ? x : y` for a boolean `b`, as `y + b * (x - y)`. -/
def srcSelect (bxy : ctx.W × ctx.W × ctx.W) : Circuit P ctx.W := do
  let b := bxy.1
  let d := bxy.2.1 - bxy.2.2
  let _ ← Circuit.assertR1C b b b
  let t ← Circuit.hint #v[b, d] fun ins => pure #v[ins[0] * ins[1]]
  let _ ← Circuit.assertR1C b d t[0]
  pure (bxy.2.2 + t[0])

lift_program liftedSelect := srcSelect via lift

/--
info: (program
  (main constraint (v0 (prod wire (prod wire wire))) wire
    (let v1 wire (fst v0))
    (let v2 (prod wire wire) (snd v0))
    (let v3 wire (fst v2))
    (let v4 (prod wire wire) (snd v0))
    (let v5 wire (snd v4))
    (let v6 wire (op wSub v3 v5))
    (let v7 (prod wire wire) (pair v1 v1))
    (let v8 (prod wire (prod wire wire)) (pair v1 v7))
    (let v9 unit (op assertR1C v8))
    (let v10 (vec 2 wire) (vecLit v1 v6))
    (let v11 (vec 1 wire)
      (op (hint 2 1) v10
        (block body hint (v12 (vec 2 field))
          (let v13 (int 32) (lit 0))
          (let v14 field (vecGet v12 v13))
          (let v15 (int 32) (lit 1))
          (let v16 field (vecGet v12 v15))
          (let v17 field (op fMul v14 v16))
          (let v18 (vec 1 field) (vecLit v17))
          (ret v18))))
    (let v19 (int 32) (lit 0))
    (let v20 wire (vecGet v11 v19))
    (let v21 (prod wire wire) (pair v6 v20))
    (let v22 (prod wire (prod wire wire)) (pair v1 v21))
    (let v23 unit (op assertR1C v22))
    (let v24 (prod wire wire) (snd v0))
    (let v25 wire (snd v24))
    (let v26 (int 32) (lit 0))
    (let v27 wire (vecGet v11 v26))
    (let v28 wire (op wAdd v25 v27))
    (ret v28)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedSelect.ast)

/-- `x = 0 ? 1 : 0`: the hint gives `x⁻¹` and the result `r`, and
`x * x⁻¹ = 1 - r` and `x * r = 0` pin `r` down. -/
def srcIsZero (x : ctx.W) : Circuit P ctx.W := do
  let ys ← Circuit.hint #v[x] fun ins => do
    let inv := ins[0]⁻¹
    pure #v[inv, 1 - ins[0] * inv]
  let _ ← Circuit.assertR1C x ys[0] ((1 : ctx.W) - ys[1])
  let _ ← Circuit.assertR1C x ys[1] ((0 : ZMod P) • (1 : ctx.W))
  pure ys[1]

lift_program liftedIsZero := srcIsZero via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (vec 1 wire) (vecLit v0))
    (let v2 (vec 2 wire)
      (op (hint 1 2) v1
        (block body hint (v3 (vec 1 field))
          (let v4 (int 32) (lit 0))
          (let v5 field (vecGet v3 v4))
          (let v6 field (op fInv v5))
          (let v7 field (op (fLit 1)))
          (let v8 (int 32) (lit 0))
          (let v9 field (vecGet v3 v8))
          (let v10 field (op fMul v9 v6))
          (let v11 field (op fSub v7 v10))
          (let v12 (vec 2 field) (vecLit v6 v11))
          (ret v12))))
    (let v13 (int 32) (lit 0))
    (let v14 wire (vecGet v2 v13))
    (let v15 wire (op wOne))
    (let v16 (int 32) (lit 1))
    (let v17 wire (vecGet v2 v16))
    (let v18 wire (op wSub v15 v17))
    (let v19 (prod wire wire) (pair v14 v18))
    (let v20 (prod wire (prod wire wire)) (pair v0 v19))
    (let v21 unit (op assertR1C v20))
    (let v22 (int 32) (lit 1))
    (let v23 wire (vecGet v2 v22))
    (let v24 field (op (fLit 0)))
    (let v25 wire (op wOne))
    (let v26 wire (op wScale v24 v25))
    (let v27 (prod wire wire) (pair v23 v26))
    (let v28 (prod wire (prod wire wire)) (pair v0 v27))
    (let v29 unit (op assertR1C v28))
    (let v30 (int 32) (lit 1))
    (let v31 wire (vecGet v2 v30))
    (ret v31)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedIsZero.ast)

/-- The sum of two bytes, which fits in 9 bits. -/
def srcByteSum (xy : ctx.W × ctx.W) : Circuit P ctx.W := do
  let a ← Circuit.rangeCheck 8 xy.1
  let b ← Circuit.rangeCheck 8 xy.2
  let s ← Circuit.rangeCheck 9 (a.val + b.val)
  pure s.val

lift_program liftedByteSum := srcByteSum via lift

/--
info: (program
  (main constraint (v0 (prod wire wire)) wire
    (let v1 wire (fst v0))
    (let v2 unit (op (rangeCheck 8) v1))
    (let v3 wire (snd v0))
    (let v4 unit (op (rangeCheck 8) v3))
    (let v5 wire (op wAdd v1 v3))
    (let v6 unit (op (rangeCheck 9) v5))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedByteSum.ast)

/-- `x ^ 8`, by squaring three times, each square a hint checked by a
product. -/
def srcPow8 (x : ctx.W) : Circuit P ctx.W := do
  let mut w := x
  for _ in (0 : BitVec 32)...<3 do
    let s ← Circuit.hint #v[w] fun ins => pure #v[ins[0] * ins[0]]
    let _ ← Circuit.assertR1C w w s[0]
    w := s[0]
  pure w

lift_program liftedPow8 := srcPow8 via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 3))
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
                (let v10 (vec 1 wire) (vecLit v9))
                (let v11 (vec 1 wire)
                  (op (hint 1 1) v10
                    (block body hint (v12 (vec 1 field))
                      (let v13 (int 32) (lit 0))
                      (let v14 field (vecGet v12 v13))
                      (let v15 field (op fMul v14 v14))
                      (let v16 (vec 1 field) (vecLit v15))
                      (ret v16))))
                (let v17 (int 32) (lit 0))
                (let v18 wire (vecGet v11 v17))
                (let v19 (prod wire wire) (pair v9 v18))
                (let v20 (prod wire (prod wire wire)) (pair v9 v19))
                (let v21 unit (op assertR1C v20))
                (let v22 (int 32) (lit 0))
                (let v23 wire (vecGet v11 v22))
                (let v24 bool (lit true))
                (let v25 (prod wire bool) (pair v23 v24))
                (let v26 wire (fst v25))
                (let v27 bool (snd v25))
                (let v28 (int 32) (lit 1))
                (let v29 (int 32) (bvAdd v8 v28))
                (let v30 bool (bvULt v29 v2))
                (let v31 bool (and v27 v30))
                (let v32 (prod (int 32) wire) (pair v29 v26))
                (let v33 (prod (prod (int 32) wire) bool) (pair v32 v31))
                (ret v33))))
          (let v34 wire (snd v6))
          (ret v34))
        (ret v0)))
    (ret v4)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedPow8.ast)

end Freiwire.Circuit.Examples.Gadgets
