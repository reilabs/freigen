module

public import Freiwire.Circuit.Examples.Gadgets
import all Freiwire.Circuit.Examples.Gadgets
public import Freiwire.Circuit.Semantics
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.ZMod

public section

set_option linter.concreteInstances false

open Freigen

namespace Freiwire.Circuit.Examples.Gadgets

open Concrete

variable [cfg : Config]

section Field
variable [Prime]

theorem cube_sound (x : ZMod cfg.P) :
    Sound.wp (srcCube x) fun r => r = x ^ 3 + 5 * x := by
  simp only [srcCube, Sound.wp_bind, Sound.wp_hint, Sound.wp_assertEqF, Sound.wp_pure]
  intro ys h₁ h₂
  change (ys.2 : ZMod cfg.P) + (5 : ℕ) * x = _
  change ys.1 = x * x at h₁
  change ys.2 = (ys.1 : ZMod cfg.P) * x at h₂
  rw [h₂, h₁]
  rw [pow_succ, sq]; push_cast; rfl

theorem cube_complete (x : ZMod cfg.P) :
    Complete.run (srcCube x) = some (x ^ 3 + 5 * x) := by
  simp [srcCube, witness]
  erw [dite_eq_left (show x * x = x * x from rfl), Option.bind_some,
    ite_eq_left (show x * x * x = x * x * x from rfl)]
  change some (x * x * x + (5 : ℕ) * x) = _
  rw [pow_succ, sq]; push_cast; rfl

theorem select_sound (b x y : ZMod cfg.P) :
    Sound.wp (srcSelect (b, x, y)) fun r => b * b = b ∧
      (b = 0 → r = y) ∧ (b = 1 → r = x) := by
  simp only [srcSelect, Sound.wp_bind, Sound.wp_assertEqF, Sound.wp_pure]
  intro h
  change _ ∧ (b = 0 → y + b * (x - y) = y) ∧ (b = 1 → y + b * (x - y) = x)
  exact ⟨h, fun h0 => by rw [h0]; ring, fun h1 => by rw [h1]; ring⟩

theorem select_complete (b x y : ZMod cfg.P) (hb : b = 0 ∨ b = 1) :
    Complete.run (srcSelect (b, x, y)) = some (if b = 1 then x else y) := by
  have hbb : b * b = b := by rcases hb with h | h <;> rw [h] <;> ring
  simp only [srcSelect, Complete.run_bind, Complete.run_assertEqF, Complete.run_pure]
  erw [dite_eq_left hbb]
  change some (y + b * (x - y)) = _
  split
  · next h => rw [h]; congr 1; ring
  · next h => rw [hb.resolve_right h]; simp

theorem isZero_sound (x : ZMod cfg.P) :
    Sound.wp (srcIsZero x) fun (r : ZMod cfg.P) =>
      (x = 0 → r = 1) ∧ (IsUnit x → r = 0) := by
  simp only [srcIsZero, Sound.wp_bind, Sound.wp_hint, Sound.wp_assertEqF, Sound.wp_pure]
  intro ys h₁ h₂
  change x * ys.1 = (1 : ℕ) - ys.2 at h₁
  change x * ys.2 = (0 : ℕ) at h₂
  refine ⟨fun h0 => ?_, fun hu => ?_⟩
  · rw [h0, zero_mul] at h₁
    push_cast at h₁
    exact (sub_eq_zero.mp h₁.symm).symm
  · exact (hu.mul_right_eq_zero).mp (by simpa using h₂)

theorem isZero_complete [Fact (Nat.Prime cfg.P)] (x : ZMod cfg.P) :
    Complete.run (srcIsZero x) = some (if x = 0 then (1 : ZMod cfg.P) else 0) := by
  simp [srcIsZero, witness]
  have h₁ : x * x⁻¹ = (1 : ℕ) - (1 - x * x⁻¹) := by push_cast; ring
  have h₂ : x * (1 - x * x⁻¹) = (0 : ℕ) := by
    by_cases h : x = 0 <;> simp [h]
  erw [dite_eq_left h₁, Option.bind_some, ite_eq_left h₂]
  change some (1 - x * x⁻¹) = _
  by_cases h : x = 0 <;> simp [h]

end Field

theorem pow8_sound (x : ZMod cfg.P) :
    Sound.wp (srcPow8 x) fun r => r = x ^ 8 := by
  simp only [srcPow8]
  iterate 3 (rw [forIn_bv_step (by decide)]; simp only [pure_bind])
  rw [forIn_bv_empty (by decide)]
  simp only [Sound.wp_bind, Sound.wp_pure]
  change ((x * x) * (x * x)) * ((x * x) * (x * x)) = _
  ring

theorem pow8_complete (x : ZMod cfg.P) :
    Complete.run (srcPow8 x) = some (x ^ 8) := by
  simp only [srcPow8]
  iterate 3 (rw [forIn_bv_step (by decide)]; simp only [pure_bind])
  rw [forIn_bv_empty (by decide)]
  change some (((x * x) * (x * x)) * ((x * x) * (x * x))) = _
  congr 1
  ring

omit cfg in
private theorem byteSum_eq (x y : BitVec 16) (hx : x.toNat < 2 ^ 8) (hy : y.toNat < 2 ^ 8) :
    ((x.setWidth 8).setWidth 9 + (y.setWidth 8).setWidth 9).toNat = x.toNat + y.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

theorem byteSum_sound (x y : BitVec 16) :
    Sound.wp (srcByteSum (x, y)) fun r => (r : BitVec 9).toNat = x.toNat + y.toNat := by
  simp only [srcByteSum, WI.narrow, Sound.wp_bind, Sound.wp_checked, Sound.wp_pure]
  intro a b
  have ha : a.val = x.setWidth 8 := a.cert.down.2
  have hb : b.val = y.setWidth 8 := b.cert.down.2
  change ((a.val : BitVec 8).setWidth 9 + (b.val : BitVec 8).setWidth 9).toNat = _
  rw [ha, hb]
  exact byteSum_eq x y a.cert.down.1 b.cert.down.1

theorem byteSum_complete (x y : BitVec 16) (hx : x.toNat < 2 ^ 8) (hy : y.toNat < 2 ^ 8) :
    (Complete.run (srcByteSum (x, y))).map BitVec.toNat = some (x.toNat + y.toNat) := by
  simp only [srcByteSum, WI.narrow, Complete.run_bind, Complete.run_pure, Complete.run_checked,
    Concrete.check]
  erw [dite_eq_left hx, dite_eq_left hy]
  exact congrArg some (byteSum_eq x y hx hy)

end Freiwire.Circuit.Examples.Gadgets
