module

public import Freiwire.Circuit.Examples.Int
import all Freiwire.Circuit.Examples.Int
public import Freiwire.Circuit.Semantics

public section

set_option linter.concreteInstances false

open Freigen

namespace Freiwire.Circuit.Examples.Int

open Concrete

variable [cfg : Config]

omit cfg in
theorem setWidth_add (a b : BitVec 32) : (a.setWidth 33 + b.setWidth 33).setWidth 32 = a + b := by
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_setWidth_of_le _ (by decide)]
  rfl

/--
info: 'Freiwire.Circuit.Examples.Int.setWidth_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms setWidth_add

theorem addXor_sound (x y : BitVec 32) :
    Sound.wp (srcAddXor (x, y)) fun r => r = x ^^^ (x + y) := by
  simp only [srcAddXor, WI.addChecked, Sound.wp_bind, Sound.wp_checked, Sound.wp_pure]
  intro s
  have hs : s.val = x.setWidth 33 + y.setWidth 33 := s.cert.down.2
  change x ^^^ (s.val : BitVec 33).setWidth 32 = _
  rw [hs, setWidth_add]

theorem addXor_complete (x y : BitVec 32) :
    Complete.run (srcAddXor (x, y)) = some (x ^^^ (x + y)) := by
  simp only [srcAddXor, WI.addChecked, Complete.run_bind, Complete.run_checked,
    Complete.run_pure, Concrete.check]
  have h : (x.setWidth 33).toNat + (y.setWidth 33).toNat < 2 ^ 33 := by
    simp only [BitVec.toNat_setWidth]
    have := x.isLt
    have := y.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  erw [dite_eq_left h]
  exact congrArg (fun z => some (x ^^^ z)) (setWidth_add x y)

theorem rot_sound (x : BitVec 32) :
    Sound.wp (srcRot x) fun r => x >>> 7 ||| x <<< 25 = 0x6A09E667 ∧
      r = (0x6A09E667 : BitVec 32).signExtend 64 := by
  simp only [srcRot, Sound.wp_bind, Sound.wp_assertEq, Sound.wp_pure]
  intro h
  exact ⟨h, congrArg (BitVec.signExtend 64) h⟩

theorem rot_complete (x : BitVec 32) (h : x >>> 7 ||| x <<< 25 = 0x6A09E667) :
    Complete.run (srcRot x) = some ((0x6A09E667 : BitVec 32).signExtend 64) := by
  simp only [srcRot, Complete.run_bind, Complete.run_assertEq, Complete.run_pure]
  erw [dite_eq_left h]
  exact congrArg (fun z : BitVec 32 => some (z.signExtend 64)) h

theorem wide_sound (a : BitVec 300) :
    Sound.wp (srcWide a) fun r =>
      a.toNat * a.toNat < 2 ^ 300 ∧ r.val = a * a :=
  Sound.certW (srcWide a)

theorem wide_complete (a : BitVec 300) (h : a.toNat * a.toNat < 2 ^ 300) :
    (Complete.run (srcWide a)).map (fun r => r.val) = some (a * a) := by
  simp only [srcWide, WI.mulChecked, Complete.run_checked, Concrete.check]
  erw [dite_eq_left h]
  rfl

def chValue (e f g : BitVec 32) :=
  if e.ult f then
    oddBits (spreadBits e + spreadBits f) ^^^ oddBits (spreadBits (~~~e) + spreadBits g)
  else e

theorem ch_sound (e f g : BitVec 32) :
    Sound.wp (srcCh (e, f, g)) fun r => r = chValue e f g := by
  unfold srcCh
  rw [Sound.wp_pure]
  change (if BitVec.ofBool (e.ult f) = 1 then _ else _) = _
  cases h : e.ult f <;> simp [chValue, h]
  rfl

end Freiwire.Circuit.Examples.Int
