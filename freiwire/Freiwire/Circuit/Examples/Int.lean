module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

open Freigen

/-!
Witness integers: checked integer operations on witnesses, lifted by the
macro. Each operation returns a fresh witness integer certified to hold its
result, which the AST erases to the integer.
-/

namespace Freiwire.Circuit.Examples.Int

open Ast Lift

variable {P : Nat} [ctx : Context P]

/-- `x ^ (x + y mod 2^32)`: the wrapping sum through a wider, checked sum. -/
def srcAddXor (p : ctx.WI 32 × ctx.WI 32) : Circuit P (ctx.WI 32) := do
  let a ← Circuit.intCast 33 p.1
  let b ← Circuit.intCast 33 p.2
  let s ← Circuit.intOp .uAdd a.val b.val
  let s ← Circuit.intCast 32 s.val
  let r ← Circuit.intOp .xor p.1 s.val
  pure r.val

lift_program liftedAddXor := srcAddXor via lift

/--
info: (program
  (main constraint (v0 (prod (wint 32) (wint 32))) (wint 32)
    (let v1 (wint 32) (fst v0))
    (let v2 (wint 33) (op (bvCast 32 33) v1))
    (let v3 (wint 32) (snd v0))
    (let v4 (wint 33) (op (bvCast 32 33) v3))
    (let v5 (prod (wint 33) (wint 33)) (pair v2 v4))
    (let v6 (wint 33) (op (uAdd 33) v5))
    (let v7 (wint 32) (op (bvCast 33 32) v6))
    (let v8 (wint 32) (fst v0))
    (let v9 (prod (wint 32) (wint 32)) (pair v8 v7))
    (let v10 (wint 32) (op (bvXor 32) v9))
    (ret v10)))
-/
#guard_msgs in #eval IO.println (liftedAddXor.ast (V := fun _ => String)).pretty

/--
info: 'Freiwire.Circuit.Examples.Int.liftedAddXor.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedAddXor.cert

/-- A rotation by known amounts, checked against a constant, then
sign-extended. -/
def srcRot (x : ctx.WI 32) : Circuit P (ctx.WI 32) := do
  let hi ← Circuit.intOpC .uShr x 7
  let lo ← Circuit.intOpC .shl x 25
  let r ← Circuit.intOp .or hi.val lo.val
  let c ← Circuit.intConst (P := P) (0x6A09E667 : BitVec 32)
  let _ ← Circuit.assertIntEq r.val c.val
  Circuit.intSExt 32 r.val >>= fun t => pure t.val

lift_program liftedRot := srcRot via lift

/--
info: (program
  (main constraint (v0 (wint 32)) (wint 32)
    (let v1 (int 32) (lit 7))
    (let v2 (prod (wint 32) (int 32)) (pair v0 v1))
    (let v3 (wint 32) (op (uShr 32 pure) v2))
    (let v4 (int 32) (lit 25))
    (let v5 (prod (wint 32) (int 32)) (pair v0 v4))
    (let v6 (wint 32) (op (uShl 32 pure) v5))
    (let v7 (prod (wint 32) (wint 32)) (pair v3 v6))
    (let v8 (wint 32) (op (bvOr 32) v7))
    (let v9 (int 32) (lit 1779033703))
    (let v10 (wint 32) (op (toWitness 32) v9))
    (let v11 (prod (wint 32) (wint 32)) (pair v8 v10))
    (let v12 unit (op (assertEq 32) v11))
    (let v13 (wint 32) (op (bvSExt 32 32) v8))
    (ret v13)))
-/
#guard_msgs in #eval IO.println (liftedRot.ast (V := fun _ => String)).pretty

/-- An operation in tail position, at a width wider than any field: its
result is the program's. -/
def srcWide (a : ctx.WI 300) : Circuit P (CertWI 300 (IntOpAssertion .uMul a a)) :=
  Circuit.intOp .uMul a a

lift_program liftedWide := srcWide via lift

/--
info: (program
  (main constraint (v0 (wint 300)) (wint 300)
    (let v1 (prod (wint 300) (wint 300)) (pair v0 v0))
    (let v2 (wint 300) (op (uMul 300) v1))
    (ret v2)))
-/
#guard_msgs in #eval IO.println (liftedWide.ast (V := fun _ => String)).pretty

/-- An operation in tail position on projections, which its result type
mentions: they are bound first, and the result is stated about them. -/
def srcTailProj (p : ctx.WI 8 × ctx.WI 8) : Circuit P (CertWI 8 (IntOpAssertion .xor p.1 p.2)) :=
  Circuit.intOp .xor p.1 p.2

lift_program liftedTailProj := srcTailProj via lift

/--
info: (program
  (main constraint (v0 (prod (wint 8) (wint 8))) (wint 8)
    (let v1 (wint 8) (fst v0))
    (let v2 (wint 8) (snd v0))
    (let v3 (prod (wint 8) (wint 8)) (pair v1 v2))
    (let v4 (wint 8) (op (bvXor 8) v3))
    (ret v4)))
-/
#guard_msgs in #eval IO.println (liftedTailProj.ast (V := fun _ => String)).pretty

end Freiwire.Circuit.Examples.Int
