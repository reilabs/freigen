import Freiwire.Circuit.Lift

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
  pure (ys[1] + (5 : ZMod P) • x)

lift_program liftedCube := srcCube via lift

/--
info: (program
  (main constraint (v0 wire) wire
    (let v1 (vec 1 wire) (vecLit v0))
    (let v2 (vec 2 wire)
      (op (hint 1 2) v1
        (block body hint (v3 (vec 1 field))
          (let v4 field (vecGet 0 v3))
          (let v5 field (op fMul v4 v4))
          (let v6 field (vecGet 0 v3))
          (let v7 field (op fMul v5 v6))
          (let v8 (vec 2 field) (vecLit v5 v7))
          (ret v8))))
    (let v9 wire (vecGet 0 v2))
    (let v10 (prod wire wire) (pair v0 v9))
    (let v11 (prod wire (prod wire wire)) (pair v0 v10))
    (let v12 unit (op assertR1C v11))
    (let v13 wire (vecGet 0 v2))
    (let v14 wire (vecGet 1 v2))
    (let v15 (prod wire wire) (pair v0 v14))
    (let v16 (prod wire (prod wire wire)) (pair v13 v15))
    (let v17 unit (op assertR1C v16))
    (let v18 wire (vecGet 1 v2))
    (let v19 field (op (fLit 5)))
    (let v20 wire (op wScale v19 v0))
    (let v21 wire (op wAdd v18 v20))
    (ret v21)))
-/
#guard_msgs in #eval IO.println (liftedCube.ast (V := fun _ => String)).pretty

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
          (let v13 field (vecGet 0 v12))
          (let v14 field (vecGet 1 v12))
          (let v15 field (op fMul v13 v14))
          (let v16 (vec 1 field) (vecLit v15))
          (ret v16))))
    (let v17 wire (vecGet 0 v11))
    (let v18 (prod wire wire) (pair v6 v17))
    (let v19 (prod wire (prod wire wire)) (pair v1 v18))
    (let v20 unit (op assertR1C v19))
    (let v21 (prod wire wire) (snd v0))
    (let v22 wire (snd v21))
    (let v23 wire (vecGet 0 v11))
    (let v24 wire (op wAdd v22 v23))
    (ret v24)))
-/
#guard_msgs in #eval IO.println (liftedSelect.ast (V := fun _ => String)).pretty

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
          (let v4 field (vecGet 0 v3))
          (let v5 field (op fInv v4))
          (let v6 field (op (fLit 1)))
          (let v7 field (vecGet 0 v3))
          (let v8 field (op fMul v7 v5))
          (let v9 field (op fSub v6 v8))
          (let v10 (vec 2 field) (vecLit v5 v9))
          (ret v10))))
    (let v11 wire (vecGet 0 v2))
    (let v12 wire (op wOne))
    (let v13 wire (vecGet 1 v2))
    (let v14 wire (op wSub v12 v13))
    (let v15 (prod wire wire) (pair v11 v14))
    (let v16 (prod wire (prod wire wire)) (pair v0 v15))
    (let v17 unit (op assertR1C v16))
    (let v18 wire (vecGet 1 v2))
    (let v19 field (op (fLit 0)))
    (let v20 wire (op wOne))
    (let v21 wire (op wScale v19 v20))
    (let v22 (prod wire wire) (pair v18 v21))
    (let v23 (prod wire (prod wire wire)) (pair v0 v22))
    (let v24 unit (op assertR1C v23))
    (let v25 wire (vecGet 1 v2))
    (ret v25)))
-/
#guard_msgs in #eval IO.println (liftedIsZero.ast (V := fun _ => String)).pretty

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
#guard_msgs in #eval IO.println (liftedByteSum.ast (V := fun _ => String)).pretty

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
    (let f3 (fn (prod (int 32) wire) (prod wire bool))
      (fun (v4 (prod (int 32) wire))
        (let v5 (int 32) (fst v4))
        (let v6 wire (snd v4))
        (let v7 (vec 1 wire) (vecLit v6))
        (let v8 (vec 1 wire)
          (op (hint 1 1) v7
            (block body hint (v9 (vec 1 field))
              (let v10 field (vecGet 0 v9))
              (let v11 field (op fMul v10 v10))
              (let v12 (vec 1 field) (vecLit v11))
              (ret v12))))
        (let v13 wire (vecGet 0 v8))
        (let v14 (prod wire wire) (pair v6 v13))
        (let v15 (prod wire (prod wire wire)) (pair v6 v14))
        (let v16 unit (op assertR1C v15))
        (let v17 wire (vecGet 0 v8))
        (let v18 bool (lit true))
        (let v19 (prod wire bool) (pair v17 v18))
        (ret v19)))
    (let v20 bool (bvULt v1 v2))
    (let v21 wire
      (if v20
        (do
          (let v22 (prod (int 32) wire) (pair v1 v0))
          (let v23 (prod (int 32) wire)
            (loop v22
              (fun (v24 (prod (int 32) wire))
                (let v25 (int 32) (fst v24))
                (let v26 (prod wire bool) (app f3 v24))
                (let v27 wire (fst v26))
                (let v28 bool (snd v26))
                (let v29 (int 32) (lit 1))
                (let v30 (int 32) (bvAdd v25 v29))
                (let v31 bool (bvULt v30 v2))
                (let v32 bool (and v28 v31))
                (let v33 (prod (int 32) wire) (pair v30 v27))
                (let v34 (prod (prod (int 32) wire) bool) (pair v33 v32))
                (ret v34))))
          (let v35 wire (snd v23))
          (ret v35))
        (ret v0)))
    (ret v21)))
-/
#guard_msgs in #eval IO.println liftedPow8.ast.pretty

/-- Addition modulo `2^32`: the checked sum at 33 bits, truncated. -/
def add32 (ab : ctx.WI 32 × ctx.WI 32) : Circuit P (ctx.WI 32) := do
  let a ← Circuit.intCast 33 ab.1
  let b ← Circuit.intCast 33 ab.2
  let s ← Circuit.intOp .uAdd a.val b.val
  let r ← Circuit.intCast 32 s.val
  pure r.val

/-- `x ^ y` rotated right by `r`, for `0 < r < 32`. -/
def xorRotr (xyr : (ctx.WI 32 × ctx.WI 32) × BitVec 32) : Circuit P (ctx.WI 32) := do
  let x ← Circuit.intOp .xor xyr.1.1 xyr.1.2
  let hi ← Circuit.intOpC .uShr x.val xyr.2
  let lo ← Circuit.intOpC .shl x.val (32 - xyr.2)
  let r ← Circuit.intOp .or hi.val lo.val
  pure r.val

/-- The BLAKE2s mixing function `G` on the words `a b c d`, with the message
words `x y`. -/
def srcBlake2sMix (v : (ctx.WI 32 × ctx.WI 32 × ctx.WI 32 × ctx.WI 32) × ctx.WI 32 × ctx.WI 32) :
    Circuit P (ctx.WI 32 × ctx.WI 32 × ctx.WI 32 × ctx.WI 32) := do
  let a ← add32 (v.1.1, v.1.2.1)
  let a ← add32 (a, v.2.1)
  let d ← xorRotr ((v.1.2.2.2, a), 16)
  let c ← add32 (v.1.2.2.1, d)
  let b ← xorRotr ((v.1.2.1, c), 12)
  let a ← add32 (a, b)
  let a ← add32 (a, v.2.2)
  let d ← xorRotr ((d, a), 8)
  let c ← add32 (c, d)
  let b ← xorRotr ((b, c), 7)
  pure (a, b, c, d)

lift_program liftedBlake2sMix := srcBlake2sMix via lift using [add32, xorRotr]

/--
info: (program
  (define f0 constraint (v1 (prod (wint 32) (wint 32))) (wint 32)
    (let v2 (wint 32) (fst v1))
    (let v3 (wint 33) (op (bvCast 32 33) v2))
    (let v4 (wint 32) (snd v1))
    (let v5 (wint 33) (op (bvCast 32 33) v4))
    (let v6 (prod (wint 33) (wint 33)) (pair v3 v5))
    (let v7 (wint 33) (op (uAdd 33) v6))
    (let v8 (wint 32) (op (bvCast 33 32) v7))
    (ret v8))
  (define f9 constraint (v10 (prod (prod (wint 32) (wint 32)) (int 32))) (wint 32)
    (let v11 (prod (wint 32) (wint 32)) (fst v10))
    (let v12 (wint 32) (fst v11))
    (let v13 (prod (wint 32) (wint 32)) (fst v10))
    (let v14 (wint 32) (snd v13))
    (let v15 (prod (wint 32) (wint 32)) (pair v12 v14))
    (let v16 (wint 32) (op (bvXor 32) v15))
    (let v17 (int 32) (snd v10))
    (let v18 (prod (wint 32) (int 32)) (pair v16 v17))
    (let v19 (wint 32) (op (uShr 32 pure) v18))
    (let v20 (int 32) (lit 32))
    (let v21 (int 32) (snd v10))
    (let v22 (int 32) (bvSub v20 v21))
    (let v23 (prod (wint 32) (int 32)) (pair v16 v22))
    (let v24 (wint 32) (op (uShl 32 pure) v23))
    (let v25 (prod (wint 32) (wint 32)) (pair v19 v24))
    (let v26 (wint 32) (op (bvOr 32) v25))
    (ret v26))
  (main constraint (v27 (prod (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32)))) (prod (wint 32) (wint 32)))) (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32))))
    (let v28 (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32))))
      (fst v27))
    (let v29 (wint 32) (fst v28))
    (let v30 (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32))))
      (fst v27))
    (let v31 (prod (wint 32) (prod (wint 32) (wint 32))) (snd v30))
    (let v32 (wint 32) (fst v31))
    (let v33 (prod (wint 32) (wint 32)) (pair v29 v32))
    (let v34 (wint 32) (app f0 v33))
    (let v35 (prod (wint 32) (wint 32)) (snd v27))
    (let v36 (wint 32) (fst v35))
    (let v37 (prod (wint 32) (wint 32)) (pair v34 v36))
    (let v38 (wint 32) (app f0 v37))
    (let v39 (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32))))
      (fst v27))
    (let v40 (prod (wint 32) (prod (wint 32) (wint 32))) (snd v39))
    (let v41 (prod (wint 32) (wint 32)) (snd v40))
    (let v42 (wint 32) (snd v41))
    (let v43 (prod (wint 32) (wint 32)) (pair v42 v38))
    (let v44 (int 32) (lit 16))
    (let v45 (prod (prod (wint 32) (wint 32)) (int 32)) (pair v43 v44))
    (let v46 (wint 32) (app f9 v45))
    (let v47 (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32))))
      (fst v27))
    (let v48 (prod (wint 32) (prod (wint 32) (wint 32))) (snd v47))
    (let v49 (prod (wint 32) (wint 32)) (snd v48))
    (let v50 (wint 32) (fst v49))
    (let v51 (prod (wint 32) (wint 32)) (pair v50 v46))
    (let v52 (wint 32) (app f0 v51))
    (let v53 (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32))))
      (fst v27))
    (let v54 (prod (wint 32) (prod (wint 32) (wint 32))) (snd v53))
    (let v55 (wint 32) (fst v54))
    (let v56 (prod (wint 32) (wint 32)) (pair v55 v52))
    (let v57 (int 32) (lit 12))
    (let v58 (prod (prod (wint 32) (wint 32)) (int 32)) (pair v56 v57))
    (let v59 (wint 32) (app f9 v58))
    (let v60 (prod (wint 32) (wint 32)) (pair v38 v59))
    (let v61 (wint 32) (app f0 v60))
    (let v62 (prod (wint 32) (wint 32)) (snd v27))
    (let v63 (wint 32) (snd v62))
    (let v64 (prod (wint 32) (wint 32)) (pair v61 v63))
    (let v65 (wint 32) (app f0 v64))
    (let v66 (prod (wint 32) (wint 32)) (pair v46 v65))
    (let v67 (int 32) (lit 8))
    (let v68 (prod (prod (wint 32) (wint 32)) (int 32)) (pair v66 v67))
    (let v69 (wint 32) (app f9 v68))
    (let v70 (prod (wint 32) (wint 32)) (pair v52 v69))
    (let v71 (wint 32) (app f0 v70))
    (let v72 (prod (wint 32) (wint 32)) (pair v59 v71))
    (let v73 (int 32) (lit 7))
    (let v74 (prod (prod (wint 32) (wint 32)) (int 32)) (pair v72 v73))
    (let v75 (wint 32) (app f9 v74))
    (let v76 (prod (wint 32) (wint 32)) (pair v71 v69))
    (let v77 (prod (wint 32) (prod (wint 32) (wint 32))) (pair v75 v76))
    (let v78 (prod (wint 32) (prod (wint 32) (prod (wint 32) (wint 32))))
      (pair v65 v77))
    (ret v78)))
-/
#guard_msgs in #eval IO.println (liftedBlake2sMix.ast (V := fun _ => String)).pretty

end Freiwire.Circuit.Examples.Gadgets
