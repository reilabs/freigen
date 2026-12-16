module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

set_option linter.concreteInstances false

open Freigen

/-!
Witness integers: wrapping operations are pure, checked ones are effects
returning a certified witness, which the AST erases to the witness. Every
program here is portable: it holds in every context.
-/

namespace Freiwire.Circuit.Examples.Int

open Ast Lift

variable [ctx : Context]

/-- `x ^ (x + y mod 2^32)`: the wrapping sum through a wider, checked sum. -/
def srcAddXor (p : WI 32 × WI 32) : Circuit (WI 32) := do
  let s ← WI.addChecked (WI.setWidth 33 p.1) (WI.setWidth 33 p.2)
  pure (p.1 ^^^ WI.setWidth 32 s.val)

lift_program liftedAddXor := srcAddXor via lift

/--
info: (program
  (main constraint (v0 (prod (wint 32) (wint 32))) (wint 32)
    (let v1 (wint 32) (fst v0))
    (let v2 (wint 33) (op (setWidth 32 33) v1))
    (let v3 (wint 32) (snd v0))
    (let v4 (wint 33) (op (setWidth 32 33) v3))
    (let v5 (prod (wint 33) (wint 33)) (pair v2 v4))
    (let v6 (wint 33) (op (checked (addNoOvf 33)) v5))
    (let v7 (wint 32) (fst v0))
    (let v8 (wint 32) (op (setWidth 33 32) v6))
    (let v9 (wint 32) (op (xor 32) v7 v8))
    (ret v9)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedAddXor.ast)

/--
info: 'Freiwire.Circuit.Examples.Int.liftedAddXor.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedAddXor.cert

/-- A rotation by known amounts, checked against a constant, then
sign-extended. -/
def srcRot (x : WI 32) : Circuit (WI 64) := do
  let r := (x >>> 7) ||| (x <<< 25)
  let _ ← assertEq r (0x6A09E667 : BitVec 32)
  pure (WI.signExtend 64 r)

lift_program liftedRot := srcRot via lift

/--
info: (program
  (main constraint (v0 (wint 32)) (wint 64)
    (let v1 (wint 32) (op (lshr 32 7) v0))
    (let v2 (wint 32) (op (shl 32 25) v0))
    (let v3 (wint 32) (op (or 32) v1 v2))
    (let v4 (int 32) (lit 1779033703))
    (let v5 (wint 32) (op (embed 32) v4))
    (let v6 (prod (wint 32) (wint 32)) (pair v3 v5))
    (let v7 unit (op (assertEq 32) v6))
    (let v8 (wint 64) (op (signExtend 32 64) v3))
    (ret v8)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedRot.ast)

/-- A checked operation in tail position, at a width wider than any field: its
result is the program's. -/
def srcWide (a : WI 300) : Circuit (CertW (.wi 300) (CheckedAssertion (.mulNoOvf 300) h![a, a])) :=
  WI.mulChecked a a

lift_program liftedWide := srcWide via lift

/--
info: (program
  (main constraint (v0 (wint 300)) (wint 300)
    (let v1 (prod (wint 300) (wint 300)) (pair v0 v0))
    (let v2 (wint 300) (op (checked (mulNoOvf 300)) v1))
    (ret v2)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedWide.ast)

/-- A checked operation in tail position on projections, which its result type
mentions: they are bound first, and the result is stated about them. -/
def srcTailProj (p : WI 8 × WI 8) :
    Circuit (CertW (.wi 8) (CheckedAssertion (.addNoOvf 8) h![p.1, p.2])) :=
  WI.addChecked p.1 p.2

lift_program liftedTailProj := srcTailProj via lift

/--
info: (program
  (main constraint (v0 (prod (wint 8) (wint 8))) (wint 8)
    (let v1 (wint 8) (fst v0))
    (let v2 (wint 8) (snd v0))
    (let v3 (prod (wint 8) (wint 8)) (pair v1 v2))
    (let v4 (wint 8) (op (checked (addNoOvf 8)) v3))
    (ret v4)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedTailProj.ast)

/-- Comparisons, selection and spreads: `ch(e, f, g)` the SHA-256 way, each `and` the odd
bits of a sum of spreads (whose even bits are the `xor`), and a selection by a
comparison. -/
def srcCh (efg : WI 32 × WI 32 × WI 32) : Circuit (WI 32) := do
  let e := efg.1
  let f := efg.2.1
  let g := efg.2.2
  let ef := WI.oddBits (e.spread + f.spread)
  let neg := WI.oddBits ((~~~e).spread + g.spread)
  pure (WI.select (e.ult f) (ef ^^^ neg) e)

lift_program liftedCh := srcCh via lift

/--
info: (program
  (main constraint (v0 (prod (wint 32) (prod (wint 32) (wint 32)))) (wint 32)
    (let v1 (wint 32) (fst v0))
    (let v2 (prod (wint 32) (wint 32)) (snd v0))
    (let v3 (wint 32) (fst v2))
    (let v4 (prod (wint 32) (wint 32)) (snd v0))
    (let v5 (wint 32) (snd v4))
    (let v6 (wint 64) (op (spread 32) v1))
    (let v7 (wint 64) (op (spread 32) v3))
    (let v8 (wint 64) (op (add 64) v6 v7))
    (let v9 (wint 32) (op (oddBits 32) v8))
    (let v10 (wint 32) (op (not 32) v1))
    (let v11 (wint 64) (op (spread 32) v10))
    (let v12 (wint 64) (op (spread 32) v5))
    (let v13 (wint 64) (op (add 64) v11 v12))
    (let v14 (wint 32) (op (oddBits 32) v13))
    (let v15 (wint 1) (op (ult 32) v1 v3))
    (let v16 (wint 32) (op (xor 32) v9 v14))
    (let v17 (wint 32) (op (select 32) v15 v16 v1))
    (ret v17)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedCh.ast)

/--
info: 'Freiwire.Circuit.Examples.Int.liftedCh.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedCh.cert

end Freiwire.Circuit.Examples.Int
