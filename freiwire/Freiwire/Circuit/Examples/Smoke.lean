module

public import Freiwire.Circuit.Lift
meta import Freiwire.Circuit.Lift

public section

set_option linter.concreteInstances false

open Freigen

/-!
One lifted program per feature of the DSL: assertions, pure arithmetic,
checked and unchecked operations, hints, queries and native field elements.
-/

namespace Freiwire.Circuit.Examples.Smoke

open Ast Lift

variable [ctx : Context]

/-- Pure wrapping arithmetic, then an assertion. -/
def srcArith (p : WI 32 × WI 32) : Circuit (WI 32) := do
  let s := (p.1 + p.2) ^^^ (p.1 >>> 3)
  let _ ← assertEq s p.2
  pure (s.rotateRight 7)

lift_program liftedArith := srcArith via lift

/--
info: (program
  (main constraint (v0 (prod (wint 32) (wint 32))) (wint 32)
    (let v1 (wint 32) (fst v0))
    (let v2 (wint 32) (snd v0))
    (let v3 (wint 32) (op (add 32) v1 v2))
    (let v4 (wint 32) (fst v0))
    (let v5 (wint 32) (op (lshr 32 3) v4))
    (let v6 (wint 32) (op (xor 32) v3 v5))
    (let v7 (wint 32) (snd v0))
    (let v8 (prod (wint 32) (wint 32)) (pair v6 v7))
    (let v9 unit (op (assertEq 32) v8))
    (let v10 (wint 32) (op (rotr 32 7) v6))
    (ret v10)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedArith.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedArith.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedArith.cert

/-- A checked sum: the result is the fresh witness, its certificate erased. -/
def srcChecked (p : WI 8 × WI 8) : Circuit (WI 8) := do
  let s ← WI.addChecked p.1 p.2
  let r ← WI.narrow 4 s.val
  pure (WI.setWidth 8 r.val)

lift_program liftedChecked := srcChecked via lift

/--
info: (program
  (main constraint (v0 (prod (wint 8) (wint 8))) (wint 8)
    (let v1 (wint 8) (fst v0))
    (let v2 (wint 8) (snd v0))
    (let v3 (prod (wint 8) (wint 8)) (pair v1 v2))
    (let v4 (wint 8) (op (checked (addNoOvf 8)) v3))
    (let v5 (wint 4) (op (checked (narrow 8 4)) v4))
    (let v6 (wint 8) (op (setWidth 4 8) v5))
    (ret v6)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedChecked.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedChecked.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedChecked.cert

/-- An unchecked sum of two 4-bit values in 8 bits: it cannot overflow, which
the range built into `WI 4` proves, for every valuation. -/
def srcUnchecked (p : WI 4 × WI 4) : Circuit (WI 8) :=
  pure (WI.addNoOvf (p.1.setWidth 8) (p.2.setWidth 8) (Cert.triv fun ρ => by
    simp only [Valuation.vals', Wires.vals, PartialOp.pre, Valuation.val_setWidth,
      BitVec.toNat_setWidth]
    have := (ρ.val p.1).isLt
    have := (ρ.val p.2).isLt
    omega))

lift_program liftedUnchecked := srcUnchecked via lift

/--
info: (program
  (main constraint (v0 (prod (wint 4) (wint 4))) (wint 8)
    (let v1 (wint 4) (fst v0))
    (let v2 (wint 8) (op (setWidth 4 8) v1))
    (let v3 (wint 4) (snd v0))
    (let v4 (wint 8) (op (setWidth 4 8) v3))
    (let v5 (wint 8) (op (unchecked (addNoOvf 8)) v2 v4))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedUnchecked.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedUnchecked.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedUnchecked.cert

/-- Division by a hint: quotient and remainder, read from the operands. -/
def srcHint (p : WI 32 × WI 32) : Circuit (WI 32) := do
  let qr ← hint do
    let x ← read p.1
    let y ← read p.2
    pure (x / y, x % y)
  let _ ← assertEq (qr.1 * p.2 + qr.2) p.1
  pure qr.1

lift_program liftedHint := srcHint via lift

/--
info: (program
  (main constraint (v0 (prod (wint 32) (wint 32))) (wint 32)
    (let v1 unit (lit ()))
    (let v2 (prod (wint 32) (wint 32))
      (op (hint (prod (wint 32) (wint 32))) v1
        (block body hint (v3 unit)
          (let v4 (wint 32) (fst v0))
          (let v5 (int 32) (op (read 32) v4))
          (let v6 (wint 32) (snd v0))
          (let v7 (int 32) (op (read 32) v6))
          (let v8 (int 32) (bvUDiv v5 v7))
          (let v9 (int 32) (bvUMod v5 v7))
          (let v10 (prod (int 32) (int 32)) (pair v8 v9))
          (ret v10))))
    (let v11 (wint 32) (fst v2))
    (let v12 (wint 32) (snd v0))
    (let v13 (wint 32) (op (mul 32) v11 v12))
    (let v14 (wint 32) (snd v2))
    (let v15 (wint 32) (op (add 32) v13 v14))
    (let v16 (wint 32) (fst v0))
    (let v17 (prod (wint 32) (wint 32)) (pair v15 v16))
    (let v18 unit (op (assertEq 32) v17))
    (let v19 (wint 32) (fst v2))
    (ret v19)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedHint.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedHint.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedHint.cert

/-- A branch on whether the system has bit commitments. -/
def srcBits (x : WI 32) : Circuit (WI 32) := do
  let b ← hasBitCommitments
  if b then pure (x ^^^ 5) else pure (x + (7 : BitVec 32))

lift_program liftedBits := srcBits via lift

/--
info: (program
  (main constraint (v0 (wint 32)) (wint 32)
    (let v1 unit (lit ()))
    (let v2 bool (op hasBitCommitments v1))
    (let v3 (wint 32)
      (if v2
        (do
          (let v4 (wint 32) (op (const 32 5)))
          (let v5 (wint 32) (op (xor 32) v0 v4))
          (ret v5))
        (do
          (let v6 (int 32) (lit 7))
          (let v7 (wint 32) (op (embed 32) v6))
          (let v8 (wint 32) (op (add 32) v0 v7))
          (ret v8))))
    (ret v3)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedBits.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedBits.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedBits.cert

/-- A query in tail position: its evidence is erased to whether there is any. -/
def srcPrimeGt (x : BitVec 64) : Circuit (Option (PLift (ctx.HasPrime ∧ x.toNat < ctx.P))) :=
  primeGt x

lift_program liftedPrimeGt := srcPrimeGt via lift

/--
info: (program
  (main constraint (v0 (int 64)) bool
    (let v1 bool (op (primeGt 64) v0))
    (ret v1)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedPrimeGt.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedPrimeGt.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedPrimeGt.cert

/-- Native field arithmetic. -/
def srcNF (x : NF) : Circuit NF := pure (x * x + 3 - x⁻¹)

lift_program liftedNF := srcNF via lift

/--
info: (program
  (main constraint (v0 fwire) fwire
    (let v1 fwire (op nfMul v0 v0))
    (let v2 fwire (op (constNF 3)))
    (let v3 fwire (op nfAdd v1 v2))
    (let v4 fwire (op nfInv v0))
    (let v5 fwire (op nfSub v3 v4))
    (ret v5)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedNF.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedNF.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedNF.cert

/-- A branch on the prime, with its evidence: native field arithmetic where the prime
is 7, wrapping arithmetic elsewhere. -/
def srcPrimeEq (x : WI 8) : Circuit (WI 8) := do
  let r ← primeEq (7 : BitVec 8)
  if h : r.isSome then
    have : Prime := ⟨(r.get h).down.1⟩
    let y ← NF.toWI 8 (x.toNF * x.toNF)
    pure y.val
  else pure (x * x)

lift_program liftedPrimeEq := srcPrimeEq via lift

/--
info: (program
  (main constraint (v0 (wint 8)) (wint 8)
    (let v1 (int 8) (lit 7))
    (let v2 bool (op (primeEq 8) v1))
    (let v3 (wint 8)
      (if v2
        (do
          (let v4 fwire (op (toNF 8) v0))
          (let v5 fwire (op nfMul v4 v4))
          (let v6 (wint 8) (op (checked (toWI 8)) v5))
          (ret v6))
        (do (let v7 (wint 8) (op (mul 8) v0 v0)) (ret v7))))
    (ret v3)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedPrimeEq.ast)

/--
info: 'Freiwire.Circuit.Examples.Smoke.liftedPrimeEq.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedPrimeEq.cert

end Freiwire.Circuit.Examples.Smoke
