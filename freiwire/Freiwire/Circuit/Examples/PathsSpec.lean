module

public import Freiwire.Circuit.Examples.Paths
import all Freiwire.Circuit.Examples.Paths
public import Freiwire.Circuit.Semantics

public section

set_option linter.concreteInstances false

namespace Freiwire.Circuit.Examples.Paths

open Concrete

private def maj (a b c : BitVec 8) := (a &&& b) ||| (a &&& c) ||| (b &&& c)

/-- Bitwise majority followed by wrapping byte addition. -/
def pathsValue (a b c : BitVec 8) : BitVec 8 :=
  maj a b c + a

private def sum18 (a b c : BitVec 8) : BitVec 18 :=
  (spreadBits a).setWidth 18 + (spreadBits b).setWidth 18 + (spreadBits c).setWidth 18

private def join18 (e o : BitVec 8) : BitVec 18 :=
  (spreadBits e).setWidth 18 + (spreadBits o ++ (0 : BitVec 1)).setWidth 18

-- A pointwise identity between bit counts also holds for their weighted sums.
private theorem slots {n : Nat} (a b c e o : Fin n → Bool)
    (h : ∀ i, (a i).toNat + (b i).toNat + (c i).toNat = (e i).toNat + 2 * (o i).toNat) :
    Nat.ofBits a + Nat.ofBits b + Nat.ofBits c = Nat.ofBits e + 2 * Nat.ofBits o := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.ofBits_succ]
    have := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ) (e ∘ Fin.succ)
      (o ∘ Fin.succ) (fun i => h i.succ)
    specialize h 0
    omega

-- Each two-bit slot stores parity in its low bit and majority in its high bit.
private theorem sum_eq (a b c : BitVec 8) :
    sum18 a b c = join18 (a ^^^ b ^^^ c) (maj a b c) := by
  have count (x y z : Bool) : x.toNat + y.toNat + z.toNat =
      (x ^^ y ^^ z).toNat + 2 * ((x && y) || (x && z) || (y && z)).toNat := by
    cases x <;> cases y <;> cases z <;> rfl
  have h : (spreadBits a).toNat + (spreadBits b).toNat + (spreadBits c).toNat =
      (spreadBits (a ^^^ b ^^^ c)).toNat + 2 * (spreadBits (maj a b c)).toNat := by
    simp only [spreadBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow _)]
    apply slots
    intro i
    by_cases hi : i.val % 2 = 0
    · simp only [hi, decide_true, Bool.true_and, maj, BitVec.getLsbD_xor,
        BitVec.getLsbD_or, BitVec.getLsbD_and]
      apply count
    · simp [hi]
  apply BitVec.eq_of_toNat_eq
  simp only [sum18, join18, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_append_eq_mul_add, show (0 : BitVec 1).toNat = 0 from rfl]
  omega

private theorem join_or (e o : BitVec 8) : join18 e o =
    (spreadBits e).setWidth 18 ||| (spreadBits o ++ (0 : BitVec 1)).setWidth 18 := by
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    spreadBits, BitVec.getLsbD_ofNat, Nat.testBit_ofBits]
  split <;> split <;> simp_all
  grind

private theorem unpack (e o : BitVec 8) :
    evenBits (n := 8) ((join18 e o).setWidth 16) = e ∧
    oddBits (n := 8) ((join18 e o).setWidth 16) = o := by
  rw [join_or]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [evenBits, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ hi]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_append,
      spreadBits, BitVec.getLsbD_ofNat, Nat.testBit_ofBits]
    grind
  · rw [oddBits, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ hi]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_append,
      spreadBits, BitVec.getLsbD_ofNat, Nat.testBit_ofBits]
    grind

private theorem portable (a b c : BitVec 8) :
    oddBits (n := 8) (spreadBits a + spreadBits b + spreadBits c) + a = pathsValue a b c := by
  have h := congrArg (BitVec.setWidth 16) (sum_eq a b c)
  simp only [sum18, BitVec.setWidth_add _ _ (by decide : 16 ≤ 18),
    BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 18), BitVec.setWidth_eq] at h
  rw [h, (unpack _ _).2]
  rfl

private theorem recover (a b c e o : BitVec 8) (h : sum18 a b c = join18 e o) :
    o + a = pathsValue a b c := by
  rw [← (unpack e o).2, ← h, sum_eq, (unpack _ _).2]
  rfl

private def pack (v : BitVec 16) : BitVec 8 :=
  let v := v &&& 0x5555
  let v := (v ||| (v >>> (1 : BitVec 16))) &&& 0x3333
  let v := (v ||| (v >>> (2 : BitVec 16))) &&& 0x0F0F
  let v := (v ||| (v >>> (4 : BitVec 16))) &&& 0x00FF
  v.setWidth 8

private theorem pack_eq (x : BitVec 16) :
    pack x = evenBits (n := 8) x ∧ pack (x >>> (1 : BitVec 16)) = oddBits (n := 8) x := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp only [pack, evenBits, oddBits, BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ hi,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
    iterate 8
      cases i
      · simp +decide
      rename_i i
    omega

private theorem split_sum (a b c : BitVec 8) :
    let v := (sum18 a b c).setWidth 16
    sum18 a b c = join18 (pack v) (pack (v >>> (1 : BitVec 16))) := by
  dsimp only
  rw [(pack_eq _).2, (pack_eq _).1, sum_eq, (unpack _ _).1, (unpack _ _).2]

private theorem carry_eq (x y : BitVec 8) :
    let s := x.setWidth 9 + y.setWidth 9
    s = (s >>> (8 : BitVec 9)).setWidth 1 ++ s.setWidth 8 := by
  intro s
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_setWidth, BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (8 : BitVec 9).toNat = 8 from rfl]
  have := s.isLt
  omega

private theorem low_byte (x y r : BitVec 8) (k : BitVec 1)
    (h : x.setWidth 9 + y.setWidth 9 = k ++ r) : r = x + y := by
  have he := congrArg (BitVec.setWidth 8) h
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_append_eq_right,
    BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide)] at he
  exact he.symm

variable [cfg : Config]

theorem paths_sound (a b c : BitVec 8) :
    Sound.wp (srcPaths (a, b, c)) fun r => r = pathsValue a b c := by
  simp only [srcPaths, Sound.wp_bind, Sound.wp_hasBitCommitments]
  split
  · simp only [majBits, Sound.wp_bind, Sound.wp_pure]
    change ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) + a = _
    unfold pathsValue maj
    apply congrArg (· + a)
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  · rw [Sound.wp_bind, Sound.wp_primeGt]
    split
    · simp [majSpread, addCarry]
      intro eo hs rc hr
      exact (low_byte eo.2 a rc.1 rc.2 hr).trans (recover a b c eo.1 eo.2 hs)
    · simp [majPortable]
      exact portable a b c

private theorem run_compact (x : BitVec 16) : Hint.run (compact x) = some (pack x) :=
  Hint.run_pure _

private theorem run_spread (a b c : BitVec 8) :
    ∃ r, Complete.run (majSpread (a, b, c)) = some r := by
  simp [majSpread, run_compact, witness]
  exact split_sum a b c

private theorem run_carry (x y : BitVec 8) :
    ∃ r, Complete.run (addCarry (x, y)) = some r := by
  simp only [addCarry, Complete.run_bind, Complete.run_hint, Hint.run_bind, Hint.run_read,
    Hint.run_pure, Option.bind_eq_bind, Option.bind_some, Option.map_some, Complete.run_assertEq,
    Complete.run_pure]
  split
  · simp
  · next h => exact (h (carry_eq x y)).elim

theorem paths_complete (a b c : BitVec 8) :
    Complete.run (srcPaths (a, b, c)) = some (pathsValue a b c) := by
  suffices h : ∃ r, Complete.run (srcPaths (a, b, c)) = some r by
    obtain ⟨r, hr⟩ := h
    have he := Sound.of_run (paths_sound a b c) hr
    exact hr.trans (congrArg some he)
  simp only [srcPaths, Complete.run_bind, Complete.run_hasBitCommitments,
    Option.bind_eq_bind, Option.bind_some]
  split
  · simp [majBits]
  · simp only [Complete.run_bind, Complete.run_primeGt, Option.bind_eq_bind, Option.bind_some]
    split
    · obtain ⟨m, hm⟩ := run_spread a b c
      simp only [Option.isSome_some, ite_true, Complete.run_bind, hm, Option.bind_eq_bind,
        Option.bind_some]
      exact run_carry m a
    · simp [majPortable]

/--
info: 'Freiwire.Circuit.Examples.Paths.paths_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms paths_sound

/--
info: 'Freiwire.Circuit.Examples.Paths.paths_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms paths_complete

end Freiwire.Circuit.Examples.Paths
