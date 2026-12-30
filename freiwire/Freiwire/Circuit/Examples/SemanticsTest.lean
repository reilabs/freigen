module

import Freiwire.Circuit.Examples.DivSpec
import Freiwire.Circuit.Examples.IntSpec
import Freiwire.Circuit.Examples.GadgetsSpec
meta import Freiwire.Circuit.Examples.DivSpec
meta import Freiwire.Circuit.Examples.IntSpec
meta import Freiwire.Circuit.Examples.GadgetsSpec

namespace Freiwire.Circuit.Examples

open Concrete

-- A portable source circuit with a backend-dependent result.
set_option linter.concreteInstances false in
private def backendBranch [Context] : Circuit Bool := do
  if ← hasBitCommitments then pure true else pure false

-- A generic theorem can either state a capability hypothesis or cover both branches.
example [cfg : Config] (h : cfg.bits = true) :
    Sound.wp backendBranch (fun b => b = true) := by
  simp [backendBranch, h]

example [cfg : Config] :
    Sound.wp (do let a ← hasBitCommitments; let b ← hasBitCommitments; pure (a, b))
      (fun p => p.1 = p.2) := by
  simp

example [cfg : Config] (x : BitVec 8) :
    Sound.wp (primeGt x) (fun a => a.isSome = true ↔ cfg.native = true ∧ x.toNat < cfg.P) := by
  rw [Sound.wp_primeGt]
  split <;> simp_all

section
local instance : Config := { P := 17 }
local instance : Prime := ⟨rfl⟩

example : ¬ Sound.wp backendBranch (fun b => b = true) := by
  simp [backendBranch]

example : Sound.wp (primeEq (17 : BitVec 8)) (fun a => a.isSome = true) := by
  rw [Sound.wp_primeEq]
  decide

-- A hint computes one value. A prover can supply any value of that width.
example : ¬ Sound.wp (hint (pure (7 : BitVec 8))) (fun w => w = (7 : BitVec 8)) := by
  rw [Sound.wp_hint]
  intro h
  exact (by decide : (0 : BitVec 8) ≠ 7) (h (0 : BitVec 8))

-- A failed hint stops evaluation but leaves the constraint system unchanged.
example : ¬ Sound.wp (hint (fail "failed" : Hint (BitVec 8))) (fun _ => False) := by
  rw [Sound.wp_hint]
  exact fun h => h (0 : BitVec 8)

-- In contrast, an impossible assertion or checked precondition rules out every result.
example : Sound.wp (assertEq (0 : BitVec 8) 1) (fun _ => False) := by
  rw [Sound.wp_assertEq]
  exact fun h => (by decide : (0 : BitVec 8) ≠ 1) h

example : Sound.wp (WI.narrow 8 (256 : BitVec 9)) (fun _ => False) := by
  rw [WI.narrow, Sound.wp_checked]
  intro r
  have h : (256 : BitVec 9).toNat < 2 ^ 8 := r.cert.down.1
  exact (by decide : ¬ (256 : BitVec 9).toNat < 2 ^ 8) h

example (x y : ZMod 17) : Sound.wp (assertEqF x y) (fun _ => x = y) :=
  Sound.cert (assertEqF x y)

example (x y q : ZMod 17) (h : Complete.run (Div.srcDiv (x, y)) = some q) : q * y = x := by
  have result := Sound.of_run (Div.div_sound x y) h
  exact result

#guard (Complete.run (Div.srcDiv (6, 3)) : Option (ZMod 17)) == some (2 : ZMod 17)
#guard (Complete.run (Div.srcDiv (6, 0))).isNone
#guard (Complete.run (hint (fail "failed" : Hint (BitVec 8)))).isNone
#guard (Complete.run (Gadgets.srcByteSum (255, 255)) : Option (BitVec 9)) == some (510 : BitVec 9)
#guard (Complete.run (Gadgets.srcByteSum (256, 1))).isNone
#guard (Complete.run (Int.srcWide ((1 : BitVec 300) <<< 200))).isNone
#guard (Complete.run (primeEq (17 : BitVec 8))).map Option.isSome == some true
#guard (Complete.run (primeGt (17 : BitVec 8))).map Option.isSome == some false
end

section
local instance : Config := { P := 17, native := false, bits := true }

example : Sound.wp backendBranch (fun b => b = true) := by
  have h : Config.bits = true := rfl
  simp [backendBranch, h]

example : Sound.wp hasPrime (fun a => a.isNone = true) := by
  rw [Sound.wp_hasPrime]
  decide

example : Sound.wp (primeEq (17 : BitVec 8)) (fun a => a.isNone = true) := by
  rw [Sound.wp_primeEq]
  decide

-- Unsupported capabilities are successful queries with negative answers.
#guard (Complete.run hasPrime).map Option.isSome == some false
#guard (Complete.run (primeEq (17 : BitVec 8))).map Option.isSome == some false
#guard Complete.run hasBitCommitments == some true
#guard (Complete.run (Int.srcAddXor (3, 5)) : Option (BitVec 32)) == some (11 : BitVec 32)
end

end Freiwire.Circuit.Examples
