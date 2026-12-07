import Freiwire.F2Z.Examples.EcdsaP256.Impl
import Freiwire.F2Z.Examples.P256

open Freigen

/-!
# Auxiliary ECDSA-P256 reference lemmas

Small scalar-field facts used by the public soundness and completeness
statements live here, away from both implementation and theorem boundary.
-/

namespace Freiwire.F2Z.Examples.EcdsaP256.Reference.Aux

open Freiwire.F2Z.Examples.P256
open Freiwire.F2Z.Examples.EcdsaP256.Reference

theorem inverse_eq_of_mul_eq_one {x inverse : Scalar}
    (hx : x ≠ 0) (h : x * inverse = 1) : inverse = x⁻¹ := by
  calc
    inverse = 1 * inverse := by simp
    _ = (x⁻¹ * x) * inverse := by rw [inv_mul_cancel₀ hx]
    _ = x⁻¹ * (x * inverse) := by rw [mul_assoc]
    _ = x⁻¹ := by rw [h]; simp

theorem generator_order :
    scalarModulus • P256.Reference.generator = 0 := by
  native_decide

theorem generator_nonzero : P256.Reference.generator ≠ 0 := by
  native_decide

theorem addOrderOf_generator :
    addOrderOf P256.Reference.generator = scalarModulus :=
  addOrderOf_eq_prime generator_order generator_nonzero

theorem generator_nsmul_ne_zero {k : Nat} (hk0 : k ≠ 0)
    (hk : k < scalarModulus) :
    k • P256.Reference.generator ≠ 0 := by
  intro hzero
  have hdvd : scalarModulus ∣ k := by
    rw [← addOrderOf_generator, addOrderOf_dvd_iff_nsmul_eq_zero]
    exact hzero
  exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk) hdvd

theorem addOrderOf_eq_scalarModulus {q : Point} (hq : q ≠ 0)
    (horder : scalarModulus • q = 0) :
    addOrderOf q = scalarModulus :=
  addOrderOf_eq_prime horder hq

theorem order_nsmul {q : Point}
    (horder : scalarModulus • q = 0) (k : Nat) :
    scalarModulus • (k • q) = 0 := by
  rw [smul_smul, Nat.mul_comm, ← smul_smul, horder]
  simp

theorem order_add {p q : Point}
    (hp : scalarModulus • p = 0)
    (hq : scalarModulus • q = 0) :
    scalarModulus • (p + q) = 0 := by
  rw [nsmul_add, hp, hq, add_zero]

theorem no_two_torsion_of_order {q : Point}
    (horder : scalarModulus • q = 0) : q = 0 ∨ q + q ≠ 0 := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · right
    intro htwo
    have hdvd : addOrderOf q ∣ 2 := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      simpa only [two_nsmul] using htwo
    rw [addOrderOf_eq_scalarModulus hq horder] at hdvd
    exact (by native_decide : ¬ scalarModulus ∣ 2) hdvd

end Freiwire.F2Z.Examples.EcdsaP256.Reference.Aux

namespace Freiwire.F2Z.Examples.EcdsaP256

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

open Std.WP Lean.Order Std.Internal.Order BigOperators
set_option experimental.vcgen true

namespace Aux

theorem natCast_ofBits_eq_sum {n : Nat} (f : Fin n → Bool) :
    (Nat.ofBits f : Int) =
      ∑ k : Fin n, 2 ^ k.val * (f k).toInt := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.ofBits_succ, Nat.cast_add, Nat.cast_mul, Fin.sum_univ_succ]
      simp only [Nat.cast_ofNat, Fin.val_zero, pow_zero, one_mul,
        Fin.val_succ, pow_succ]
      rw [ih, Finset.mul_sum]
      have hf : ((f 0).toNat : Int) = (f 0).toInt := by
        cases f 0 <;> rfl
      rw [hf, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply]
      ring

theorem oneHot {n : Nat} {b : Fin n → Int}
    (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hsum : ∑ i, b i = 1) : ∃! i, b i = 1 := by
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    rcases hb i with h | h <;> omega
  have hex : ∃ i, b i = 1 := by
    by_contra h
    push Not at h
    have hz : ∀ i, b i = 0 := fun i => (hb i).resolve_right (h i)
    simp [hz] at hsum
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hij
  have hmem : j ∈ (Finset.univ.erase i) := by simp [hij]
  have hle : b j ≤ ∑ k ∈ Finset.univ.erase i, b k :=
    Finset.single_le_sum (fun k _ => hb0 k) hmem
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) b
    (Finset.mem_univ i)
  rw [hi, hsum] at hsplit
  omega

theorem sum_mul_oneHot {n : Nat} (f b : Fin n → Int) (i : Fin n)
    (hi : b i = 1) (hzero : ∀ j, j ≠ i → b j = 0) :
    ∑ j, f j * b j = f i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hzsum : ∑ j ∈ Finset.univ.erase i, f j * b j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_erase.mp hj).1]
    simp
  rw [hzsum, hi]
  simp

@[simp] theorem generatorByteX_get (i : Fin 256) :
    generatorByteX[i] = Reference.xNat (i.val • P256.Reference.generator) := by
  simp [generatorByteX]

@[simp] theorem generatorByteY_get (i : Fin 256) :
    generatorByteY[i] = Reference.yNat (i.val • P256.Reference.generator) := by
  simp [generatorByteY]

end Aux

theorem windowValue_eval {k : P256.Fn} (hk : k.val.Valid ρ)
    (start width : Nat) (hfit : start + width ≤ 256) :
    (windowValue k start width hfit).eval ρ.int =
      ((BitVec.extractLsb' start width (k.val.eval ρ)).toNat : Int) := by
  let f : Fin width → Bool := fun j =>
    k.val.bits.bitsLE[start + j.val]'(by omega) |>.eval ρ.bool
  have heval := U.eval_eq_ofFnLE k.val hk
  have hextract : BitVec.extractLsb' start width (k.val.eval ρ) =
      BitVec.ofFnLE f := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [BitVec.getElem_extractLsb' hj, heval,
      BitVec.getLsbD_eq_getElem (by omega)]
    simp [BitVec.getElem_ofFnLE, f]
  rw [hextract, BitVec.toNat_ofFnLE, Aux.natCast_ofBits_eq_sum]
  unfold windowValue
  rw [LC.eval_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LC.eval_nsmul]
  simp only [nsmul_eq_mul]
  exact congrArg (fun x : Int => 2 ^ j.val * x)
    (by simpa [f] using hk ⟨start + j.val, by omega⟩)

def WindowByteSpec (ρ : WF.Valuation) (k : P256.Fn) (i : Nat)
    (out : LC ℤ) : Prop :=
  out.eval ρ.int =
    ((BitVec.extractLsb' (248 - 8 * i) 8 (k.val.eval ρ)).toNat : Int)

theorem WindowByteSpec.nonneg {out : LC ℤ}
    (h : WindowByteSpec ρ k i out) : 0 ≤ out.eval ρ.int := by
  rw [h]
  exact_mod_cast Nat.zero_le _

theorem WindowByteSpec.lt {out : LC ℤ}
    (h : WindowByteSpec ρ k i out) : out.eval ρ.int < 256 := by
  rw [h]
  exact_mod_cast (BitVec.extractLsb' (248 - 8 * i) 8
    (k.val.eval ρ)).isLt

@[spec] theorem windowByte_sound {k : P256.Fn} {i : Nat} {hi : i < 32}
    (hk : k.val.Valid ρ) :
    ⦃True⦄ Sound.interp ρ (windowByte k i hi)
    ⦃fun out => WindowByteSpec ρ k i out⦄ := by
  unfold windowByte WindowByteSpec
  vcgen
  exact windowValue_eval hk _ _ _

@[spec] theorem windowByte_complete {k : P256.Fn} {i : Nat} {hi : i < 32}
    (hk : k.val.Valid ρ) :
    ⦃True⦄ Complete.interp ρ (windowByte k i hi)
    ⦃fun out => WindowByteSpec ρ k i out⦄ := by
  unfold windowByte WindowByteSpec
  vcgen
  exact windowValue_eval hk _ _ _

def WindowDigitSpec (ρ : WF.Valuation) (k : P256.Fn) (i : Nat)
    (out : LC ℤ) : Prop :=
  out.eval ρ.int =
    ((BitVec.extractLsb' (252 - 4 * i) 4 (k.val.eval ρ)).toNat : Int)

theorem WindowDigitSpec.nonneg {out : LC ℤ}
    (h : WindowDigitSpec ρ k i out) : 0 ≤ out.eval ρ.int := by
  rw [h]
  exact_mod_cast Nat.zero_le _

theorem WindowDigitSpec.lt {out : LC ℤ}
    (h : WindowDigitSpec ρ k i out) : out.eval ρ.int < 16 := by
  rw [h]
  exact_mod_cast (BitVec.extractLsb' (252 - 4 * i) 4
    (k.val.eval ρ)).isLt

@[spec] theorem windowDigit_sound {k : P256.Fn} {i : Nat} {hi : i < 64}
    (hk : k.val.Valid ρ) :
    ⦃True⦄ Sound.interp ρ (windowDigit k i hi)
    ⦃fun out => WindowDigitSpec ρ k i out⦄ := by
  unfold windowDigit WindowDigitSpec
  vcgen
  exact windowValue_eval hk _ _ _

@[spec] theorem windowDigit_complete {k : P256.Fn} {i : Nat} {hi : i < 64}
    (hk : k.val.Valid ρ) :
    ⦃True⦄ Complete.interp ρ (windowDigit k i hi)
    ⦃fun out => WindowDigitSpec ρ k i out⦄ := by
  unfold windowDigit WindowDigitSpec
  vcgen
  exact windowValue_eval hk _ _ _

theorem addComplete_multiple_sound
    {P Q : P256.AffineSlope.Point} {q : P256.Reference.Point} {k : Nat}
    (hP : P256.Reference.NormalizedRep ρ P (k • q))
    (hQ : P256.Reference.NormalizedRep ρ Q q) :
    ⦃True⦄ Sound.interp ρ (P256.AffineSlope.addComplete P Q)
    ⦃fun out => P256.Reference.NormalizedRep ρ out ((k + 1) • q)⦄ := by
  exact Triple.intro (Triple.entails_wp_of_pre_post
    (P256.AffineSlope.addComplete_sound_normalized hP hQ)
    (fun _ => trivial)
    (fun _ h => by simpa only [add_nsmul, one_nsmul] using h))

theorem addComplete_multiple_complete
    {P Q : P256.AffineSlope.Point} {q : P256.Reference.Point} {k : Nat}
    (hPvalid : P.Valid ρ) (hQvalid : Q.Valid ρ)
    (hP : P256.Reference.NormalizedRep ρ P (k • q))
    (hQ : P256.Reference.NormalizedRep ρ Q q)
    (horder : P256.scalarModulus • q = 0) :
    ⦃True⦄ Complete.interp ρ (P256.AffineSlope.addComplete P Q)
    ⦃fun out => out.Valid ρ ∧ P256.Reference.NormalizedRep ρ out
      ((k + 1) • q)⦄ := by
  exact Triple.intro (Triple.entails_wp_of_pre_post
    (P256.AffineSlope.addComplete_complete_mathlib hPvalid hQvalid hP hQ
      (Reference.Aux.no_two_torsion_of_order
        (Reference.Aux.order_nsmul horder k)))
    (fun _ => trivial)
    (fun _ h => ⟨h.1, by
      simpa only [add_nsmul, one_nsmul] using h.2⟩))

theorem ofElems_valid {P : P256.Projective} (hP : P.Valid ρ) :
    (P256.AffineSlope.ofElems P.X P.Y).Valid ρ := by
  exact ⟨rfl, Modular.Lazy.ofElem_valid P256.base hP.1, hP.1.2,
    rfl, Modular.Lazy.ofElem_valid P256.base hP.2.1, hP.2.1.2,
    by simp [P256.AffineSlope.ofElems]⟩

@[spec] theorem materializeMultiples_sound {P : P256.Projective}
    {q : P256.Reference.Point}
    (hP : P256.Reference.Represents ρ
      (P256.AffineSlope.ofElems P.X P.Y) q) :
    ⦃True⦄ Sound.interp ρ (materializeMultiples P)
    ⦃fun table => ∀ i : Fin 16,
      P256.Reference.NormalizedRep ρ table[i] (i.val • q)⦄ := by
  have hP' : P256.Reference.NormalizedRep ρ
      (P256.AffineSlope.ofElems P.X P.Y) q := by
    refine ⟨hP, ?_⟩
    intro hq
    have hinf := P256.Reference.Aux.represents_zero (hq ▸ hP)
    simp [P256.AffineSlope.ofElems] at hinf
  unfold materializeMultiples
  lift_lets
  extract_lets p1
  vcgen [-P256.AffineSlope.addComplete_sound_normalized, addComplete_multiple_sound]
  case vc4 => exact 14
  case vc8 => exact 13
  case vc12 => exact 12
  case vc16 => exact 11
  case vc20 => exact 10
  case vc24 => exact 9
  case vc28 => exact 8
  case vc32 => exact 7
  case vc36 => exact 6
  case vc40 => exact 5
  case vc44 => exact 4
  case vc48 => exact 3
  case vc52 => exact 2
  case vc56 => exact 1
  all_goals first
    | with_reducible exact hP'
    | with_reducible assumption
    | simpa using hP'
    | skip
  rename Fin 16 => i
  fin_cases i <;>
    dsimp only [Fin.isValue, Fin.getElem_fin, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] <;>
    first
    | with_reducible assumption
    | simpa using hP'
    | simp [P256.AffineSlope.infinity,
        P256.Reference.NormalizedRep, P256.Reference.Represents,
        P256.Reference.circuitCoordinates,
        P256.Reference.coordinates]

@[spec] theorem materializeMultiples_complete {P : P256.Projective}
    {q : P256.Reference.Point}
    (hPvalid : P.Valid ρ)
    (hP : P256.Reference.Represents ρ
      (P256.AffineSlope.ofElems P.X P.Y) q)
    (horder : P256.scalarModulus • q = 0) :
    ⦃True⦄ Complete.interp ρ (materializeMultiples P)
    ⦃fun table => ∀ i : Fin 16, table[i].Valid ρ ∧
      P256.Reference.NormalizedRep ρ table[i] (i.val • q)⦄ := by
  have hP' : P256.Reference.NormalizedRep ρ
      (P256.AffineSlope.ofElems P.X P.Y) q := by
    refine ⟨hP, ?_⟩
    intro hq
    have hinf := P256.Reference.Aux.represents_zero (hq ▸ hP)
    simp [P256.AffineSlope.ofElems] at hinf
  have hPvalid' := ofElems_valid hPvalid
  have hInfinityValid : P256.AffineSlope.infinity.Valid ρ := by
    have hz : P256.zero.Valid ρ :=
      Modular.ofNat_valid P256.base 0 (by native_decide) (by native_decide)
    exact ⟨rfl, Modular.Lazy.ofElem_valid P256.base hz, hz.2,
      rfl, Modular.Lazy.ofElem_valid P256.base hz, hz.2,
      by simp [P256.AffineSlope.infinity]⟩
  unfold materializeMultiples
  lift_lets
  extract_lets p1
  vcgen [-P256.AffineSlope.addComplete_complete_mathlib, addComplete_multiple_complete]
  vcgen_trivial
  case vc99 => exact 1
  case vc96 => simpa using hP'
  all_goals
    rename Fin 16 => i
    fin_cases i <;>
      dsimp only [Fin.isValue, Fin.getElem_fin, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_succ,
        List.getElem_cons_zero]
  vcgen_trivial
  all_goals first
    | simpa using hP'
    | simp [P256.AffineSlope.infinity,
        P256.Reference.NormalizedRep, P256.Reference.Represents,
        P256.Reference.circuitCoordinates, P256.Reference.coordinates]

def IndicatorsSpec {n : Nat} (ρ : WF.Valuation) (digit : LC ℤ)
    (out : U n) : Prop :=
  out.Valid ρ ∧ ∃ i : Fin n,
    out.intBits[i].eval ρ.int = 1 ∧ digit.eval ρ.int = i.val ∧
      ∀ j : Fin n, out.intBits[j].eval ρ.int = 1 → j = i

@[spec] theorem indicators_sound {n : Nat} {digit : LC ℤ} :
    ⦃True⦄ Sound.interp ρ (indicators n digit)
    ⦃fun out => IndicatorsSpec ρ digit out⦄ := by
  unfold indicators IndicatorsSpec
  vcgen
  all_goals
    rename U n => out
    rename_i hout hsum hweighted
  case vc1 => exact hout.1
  case vc2 =>
    have hbit : ∀ i : Fin n,
        out.intBits[i].eval ρ.int = 0 ∨ out.intBits[i].eval ρ.int = 1 := by
      intro i
      have hi := hout.1 i
      cases hb : out.bits.bitsLE[i].eval ρ.bool <;>
        rw [hb] at hi <;> simp at hi
      · exact Or.inl hi
      · exact Or.inr hi
    have hsum' : ∑ i : Fin n, out.intBits[i].eval ρ.int = 1 := by
      simp only [LC.eval_zero, zero_mul, LC.eval_sub, LC.eval_sum,
        LC.eval_one] at hsum
      exact sub_eq_zero.mp hsum.symm
    rcases Aux.oneHot hbit hsum' with ⟨i, hi, hui⟩
    refine ⟨i, hi, ?_, hui⟩
    · simp only [LC.eval_zero, zero_mul, LC.eval_sub, LC.eval_sum,
        LC.eval_nsmul, nsmul_eq_mul] at hweighted
      have hzero : ∀ j : Fin n, j ≠ i →
          out.intBits[j].eval ρ.int = 0 := by
        intro j hji
        rcases hbit j with hj | hj
        · exact hj
        · exact (hji (hui j hj)).elim
      rw [show (∑ j : Fin n, (j.val : Int) *
          out.intBits[j].eval ρ.int) = i.val by
        have hrest : ∑ j ∈ (Finset.univ.erase i), (j.val : Int) *
            out.intBits[j].eval ρ.int = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hzero j (Finset.mem_erase.mp hj).1]
          simp
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hrest, hi]
        simp] at hweighted
      linarith


@[spec] theorem indicators_complete {n : Nat} {digit : LC ℤ}
    (hd0 : 0 ≤ digit.eval ρ.int) (hdlt : digit.eval ρ.int < n) :
    ⦃True⦄ Complete.interp ρ (indicators n digit)
    ⦃fun out => IndicatorsSpec ρ digit out⦄ := by
  unfold indicators
  vcgen
  let bits : Vector Bool n := Vector.ofFn fun i =>
    digit.eval ρ.int = i.val
  refine ⟨bits, rfl, ?_⟩
  apply wp_of_triple
  vcgen
  all_goals
    rename U n => out
    rename_i hout
    let chosen : Fin n := ⟨(digit.eval ρ.int).toNat,
      (Int.toNat_lt hd0).2 hdlt⟩
    have houtBool (i : Fin n) :
        out.bits.bitsLE[i].eval ρ.bool = bits[i] := by
      have heval := U.eval_eq_ofFnLE out hout.1
      have hrel := hout.2
      rw [heval] at hrel
      have heq := congrArg (fun w : BitVec n => w[i.val]) hrel
      simpa [Word.eval, BitVec.getElem_ofFnLE] using heq
    have hbit (i : Fin n) :
        out.intBits[i].eval ρ.int = if i = chosen then 1 else 0 := by
      have hi := hout.1 i
      rw [houtBool i] at hi
      by_cases h : i = chosen
      · subst i
        simp [bits, chosen, Int.toNat_of_nonneg hd0] at hi ⊢
        exact hi
      · have hne : digit.eval ρ.int ≠ (i.val : Int) := by
          intro heq
          apply h
          apply Fin.eq_of_val_eq
          dsimp [chosen]
          omega
        simp [bits, h, hne] at hi ⊢
        exact hi
    have hsum : ∑ i : Fin n, out.intBits[i].eval ρ.int = 1 := by
      simp_rw [hbit]
      simp
    have hweighted : ∑ i : Fin n, (i.val : Int) *
        out.intBits[i].eval ρ.int = digit.eval ρ.int := by
      simp_rw [hbit]
      simp [chosen, Int.toNat_of_nonneg hd0]
    have hassertSum : (LC.eval ρ.int 0) * (LC.eval ρ.int 0) =
        LC.eval ρ.int ((∑ i : Fin n, out.intBits[i]) - 1) := by
      simp only [LC.eval_zero, LC.eval_sub, LC.eval_sum, LC.eval_one]
      omega
    have hassertWeighted : (LC.eval ρ.int 0) * (LC.eval ρ.int 0) =
        LC.eval ρ.int ((∑ i : Fin n, i.val • out.intBits[i]) - digit) := by
      simp only [LC.eval_zero, LC.eval_sub, LC.eval_sum, LC.eval_nsmul,
        nsmul_eq_mul]
      omega
  case vc1 => exact hassertSum
  case vc2 => exact hassertWeighted
  case vc3 =>
    refine ⟨hout.1, chosen, ?_, ?_, ?_⟩
    · rw [hbit chosen]
      simp
    · simp [chosen, Int.toNat_of_nonneg hd0]
    · intro j hj
      rw [hbit] at hj
      split at hj
      · assumption
      · omega

@[spec] theorem windowIndicators_complete {digit : LC ℤ}
    (hd0 : 0 ≤ digit.eval ρ.int) (hdlt : digit.eval ρ.int < 16) :
    ⦃True⦄ Complete.interp ρ (windowIndicators digit)
    ⦃fun out => IndicatorsSpec ρ digit out⦄ := by
  simpa [windowIndicators] using
    (indicators_complete (ρ := ρ) (n := 16) hd0 hdlt)

@[spec] theorem byteIndicators_complete {digit : LC ℤ}
    (hd0 : 0 ≤ digit.eval ρ.int) (hdlt : digit.eval ρ.int < 256) :
    ⦃True⦄ Complete.interp ρ (byteIndicators digit)
    ⦃fun out => IndicatorsSpec ρ digit out⦄ := by
  simpa [byteIndicators] using
    (indicators_complete (ρ := ρ) (n := 256) hd0 hdlt)

@[spec] theorem windowIndicators_sound {digit : LC ℤ} :
    ⦃True⦄ Sound.interp ρ (windowIndicators digit)
    ⦃fun out => IndicatorsSpec ρ digit out⦄ := by
  simpa [windowIndicators] using
    (indicators_sound (ρ := ρ) (n := 16) (digit := digit))

@[spec] theorem byteIndicators_sound {digit : LC ℤ} :
    ⦃True⦄ Sound.interp ρ (byteIndicators digit)
    ⦃fun out => IndicatorsSpec ρ digit out⦄ := by
  simpa [byteIndicators] using
    (indicators_sound (ρ := ρ) (n := 256) (digit := digit))

def LookupRepSpec (ρ : WF.Valuation) (indicators : U 16)
    (xs : Vector P256.AffineSlope.Rep 16)
    (out : P256.AffineSlope.Rep) : Prop :=
  ∀ i : Fin 16, indicators.intBits[i].eval ρ.int = 1 →
    Modular.Lazy.evalZMod P256.base out ρ =
      Modular.Lazy.evalZMod P256.base xs[i] ρ

@[spec] theorem assertLookupRep_sound {indicators : U 16} {out : U 256}
    {xs : Vector P256.AffineSlope.Rep 16} :
    ⦃True⦄ Sound.interp ρ (assertLookupRep indicators out xs)
    ⦃fun _ => LookupRepSpec ρ indicators xs ⟨out.intVal, 2⟩⦄ := by
  unfold assertLookupRep WF.foldRange
  vcgen invariants
  · fun pref _ _ => ∀ i : Fin 16, i.val < pref.length →
      indicators.intBits[i].eval ρ.int = 1 →
      Modular.Lazy.evalZMod P256.base ⟨out.intVal, 2⟩ ρ =
        Modular.Lazy.evalZMod P256.base xs[i] ρ
  case vc1 => simp at *
  case vc2 =>
    rename_i _ hinv
    intro i hone
    exact hinv i (by simp) hone
  case vc3 =>
    rename_i pref cur suff hsplit _ hprev hassert i hi hone
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i.val < pref.length
    · exact hprev i hlt hone
    · have hieq : i.val = cur := by
        have hcur : cur = pref.length := by
          simp at hsplit
          grind
        omega
      subst cur
      simp only [LC.eval_sub, LC.eval_zero] at hassert
      rw [show indicators.intBits[i.val].eval ρ.int = 1 by simpa using hone,
        one_mul] at hassert
      have houtEq : out.intVal.eval ρ.int = xs[i].intVal.eval ρ.int := by
        simpa only [Fin.getElem_fin] using sub_eq_zero.mp hassert
      unfold Modular.Lazy.evalZMod
      rw [houtEq]

@[spec] theorem assertLookupRep_complete
    {indicators : U 16} {out : U 256}
    {xs : Vector P256.AffineSlope.Rep 16}
    (hindicators : indicators.Valid ρ)
    (heq : ∀ i : Fin 16, indicators.intBits[i].eval ρ.int = 1 →
      out.intVal.eval ρ.int = xs[i].intVal.eval ρ.int) :
    ⦃True⦄ Complete.interp ρ (assertLookupRep indicators out xs)
    ⦃fun _ => LookupRepSpec ρ indicators xs ⟨out.intVal, 2⟩⦄ := by
  have hbit (i : Fin 16) : indicators.intBits[i].eval ρ.int = 0 ∨
      indicators.intBits[i].eval ρ.int = 1 := by
    have hi := hindicators i
    cases hb : indicators.bits.bitsLE[i].eval ρ.bool <;>
      rw [hb] at hi <;> simp at hi
    · exact Or.inl hi
    · exact Or.inr hi
  unfold assertLookupRep WF.foldRange
  vcgen invariants
  · fun pref _ _ => ∀ i : Fin 16, i.val < pref.length →
      indicators.intBits[i].eval ρ.int = 1 →
      Modular.Lazy.evalZMod P256.base ⟨out.intVal, 2⟩ ρ =
        Modular.Lazy.evalZMod P256.base xs[i] ρ
  case vc1 => simp at *
  case vc2 =>
    rename_i _ hinv
    intro i hone
    exact hinv i (by simp) hone
  case vc3 =>
    rename_i pref cur suff hsplit _ hprev
    have hcur16 : cur < 16 := by
      simp at hsplit
      grind
    let fi : Fin 16 := ⟨cur, hcur16⟩
    rcases hbit fi with hz | ho
    · have hz' : indicators.intBits[cur].eval ρ.int = 0 := by
        simpa [fi] using hz
      simp [hz']
    · have ho' : indicators.intBits[cur].eval ρ.int = 1 := by
        simpa [fi] using ho
      simp only [LC.eval_sub, LC.eval_zero, ho', one_mul]
      exact sub_eq_zero.mpr (heq fi (by simpa [fi] using ho'))
  case vc4 =>
    rename_i pref cur suff hsplit _ hprev i hi hone
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i.val < pref.length
    · exact hprev i hlt hone
    · have hieq : i.val = cur := by
        have hcur : cur = pref.length := by
          simp at hsplit
          grind
        omega
      subst cur
      unfold Modular.Lazy.evalZMod
      rw [heq i hone]

@[spec] theorem lookupRep_sound {digit : LC ℤ} {indicators : U 16}
    {xs : Vector P256.AffineSlope.Rep 16} :
    ⦃True⦄ Sound.interp ρ (lookupRep digit indicators xs)
    ⦃fun out => LookupRepSpec ρ indicators xs out⦄ := by
  unfold lookupRep lookupRepWord
  vcgen

@[spec] theorem lookupRep_complete {digit : LC ℤ}
    {indicators : U 16} {xs : Vector P256.AffineSlope.Rep 16}
    (hd0 : 0 ≤ digit.eval ρ.int) (hdlt : digit.eval ρ.int < 16)
    (hindicators : IndicatorsSpec ρ digit indicators)
    (hxs : ∀ i : Fin 16, xs[i].Valid ρ ∧
      xs[i].intVal.eval ρ.int < P256.base.modulus) :
    ⦃True⦄ Complete.interp ρ (lookupRep digit indicators xs)
    ⦃fun out => LookupRepSpec ρ indicators xs out ∧ out.Valid ρ ∧
      out.intVal.eval ρ.int < P256.base.modulus ∧ out.bound = 2⦄ := by
  unfold lookupRep lookupRepWord
  vcgen
  let chosen : Fin 16 := ⟨(digit.eval ρ.int).toNat,
    (Int.toNat_lt hd0).2 hdlt⟩
  let values : Array Int := #[xs[0].intVal.eval ρ.int,
    xs[1].intVal.eval ρ.int, xs[2].intVal.eval ρ.int,
    xs[3].intVal.eval ρ.int, xs[4].intVal.eval ρ.int,
    xs[5].intVal.eval ρ.int, xs[6].intVal.eval ρ.int,
    xs[7].intVal.eval ρ.int, xs[8].intVal.eval ρ.int,
    xs[9].intVal.eval ρ.int, xs[10].intVal.eval ρ.int,
    xs[11].intVal.eval ρ.int, xs[12].intVal.eval ρ.int,
    xs[13].intVal.eval ρ.int, xs[14].intVal.eval ρ.int,
    xs[15].intVal.eval ρ.int]
  let value := values[(digit.eval ρ.int).toNat]!
  let bits : Vector Bool 256 := Vector.ofFn fun i => value.toNat.testBit i.val
  have hdNat : (digit.eval ρ.int).toNat < 16 :=
    (Int.toNat_lt hd0).2 hdlt
  have hvalues (i : Fin 16) : values[i.val] = xs[i].intVal.eval ρ.int := by
    fin_cases i <;> rfl
  have hvalue : value = xs[chosen].intVal.eval ρ.int := by
    unfold value
    rw [getElem!_pos values _ (by simpa [values] using hdNat)]
    exact hvalues chosen
  refine ⟨bits, ?_, ?_⟩
  · simp [WF.interpHint, WF.evalArgs, lookupRepHint, lookupArgs,
      bits, value, values]
  · have houtFacts (out : U 256)
        (hout : U.Rel ρ out
          (Word.eval ρ.bool { bitsLE := Vector.map LC.ofConst bits })) :
        (∀ i : Fin 16, indicators.intBits[i].eval ρ.int = 1 →
          out.intVal.eval ρ.int = xs[i].intVal.eval ρ.int) ∧
        ((⟨out.intVal, 2⟩ : P256.AffineSlope.Rep).Valid ρ ∧
          out.intVal.eval ρ.int < P256.base.modulus) := by
      have hvalue0 : 0 ≤ value := hvalue ▸ (hxs chosen).1.1
      have hvalueLt : value < P256.base.modulus := hvalue ▸ (hxs chosen).2
      have hfit : value.toNat < 2 ^ 256 := by
        apply (Int.toNat_lt hvalue0).2
        exact hvalueLt.trans (by
          norm_num [P256.base, P256.baseModulus])
      have hword :
          (Word.eval ρ.bool { bitsLE := Vector.map LC.ofConst bits }).toNat =
            value.toNat := by
        rw [show Vector.map LC.ofConst bits =
            Vector.ofFn (n := 256) fun i =>
              LC.ofConst (value.toNat.testBit i.val) by
          ext i
          simp [bits]]
        exact Modular.Aux.constWord_eval_toNat value.toNat hfit ρ
      have houtVal : out.intVal.eval ρ.int = value := by
        rw [U.Rel.intVal hout, hword, Int.toNat_of_nonneg hvalue0]
      constructor
      · intro i hi
        rcases hindicators.2 with ⟨selected, _, hdigit, hunique⟩
        have hisel := hunique i hi
        have hchosen : selected = chosen := by
          apply Fin.eq_of_val_eq
          dsimp [chosen]
          omega
        rw [hisel, hchosen]
        exact houtVal.trans hvalue
      · exact ⟨⟨U.intVal_nonneg out hout.1, by
          rw [houtVal]
          have hp : (0 : Int) < P256.base.modulus := by
            exact_mod_cast P256.base.positive
          simpa using hvalueLt.trans (by nlinarith)⟩,
          by simpa [houtVal] using hvalueLt⟩
    apply wp_of_triple
    vcgen
    all_goals rename U 256 => out
    case vc1 =>
      rename_i hout _
      exact (houtFacts out hout).2.1
    case vc2 =>
      rename_i hout _
      exact (houtFacts out hout).2.2
    case vc3 => exact hindicators.1
    case vc4 =>
      rename_i hout i hi
      exact (houtFacts out hout).1 i hi

def LookupFlagSpec (ρ : WF.Valuation) (indicators : U 16)
    (flags : Vector (LC ℤ) 16) (out : LC ℤ) : Prop :=
  ∀ i : Fin 16, indicators.intBits[i].eval ρ.int = 1 →
    out.eval ρ.int = flags[i].eval ρ.int

@[spec] theorem assertLookupFlag_sound {indicators : U 16} {out : LC ℤ}
    {flags : Vector (LC ℤ) 16} :
    ⦃True⦄ Sound.interp ρ (assertLookupFlag indicators out flags)
    ⦃fun _ => LookupFlagSpec ρ indicators flags out⦄ := by
  unfold assertLookupFlag WF.foldRange
  vcgen invariants
  · fun pref _ _ => ∀ i : Fin 16, i.val < pref.length →
      indicators.intBits[i].eval ρ.int = 1 →
      out.eval ρ.int = flags[i].eval ρ.int
  case vc1 => simp at *
  case vc2 =>
    rename_i _ hinv
    intro i hone
    exact hinv i (by simp) hone
  case vc3 =>
    rename_i pref cur suff hsplit _ hprev hassert i hi hone
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i.val < pref.length
    · exact hprev i hlt hone
    · have hieq : i.val = cur := by
        have hcur : cur = pref.length := by
          simp at hsplit
          grind
        omega
      subst cur
      simp only [LC.eval_sub, LC.eval_zero] at hassert
      rw [show indicators.intBits[i.val].eval ρ.int = 1 by simpa using hone,
        one_mul] at hassert
      simpa only [Fin.getElem_fin] using sub_eq_zero.mp hassert

@[spec] theorem assertLookupFlag_complete {indicators : U 16} {out : LC ℤ}
    {flags : Vector (LC ℤ) 16}
    (hindicators : indicators.Valid ρ)
    (heq : ∀ i : Fin 16, indicators.intBits[i].eval ρ.int = 1 →
      out.eval ρ.int = flags[i].eval ρ.int) :
    ⦃True⦄ Complete.interp ρ (assertLookupFlag indicators out flags)
    ⦃fun _ => LookupFlagSpec ρ indicators flags out⦄ := by
  have hbit (i : Fin 16) : indicators.intBits[i].eval ρ.int = 0 ∨
      indicators.intBits[i].eval ρ.int = 1 := by
    have hi := hindicators i
    cases hb : indicators.bits.bitsLE[i].eval ρ.bool <;>
      rw [hb] at hi <;> simp at hi
    · exact Or.inl hi
    · exact Or.inr hi
  unfold assertLookupFlag WF.foldRange
  vcgen invariants
  · fun pref _ _ => ∀ i : Fin 16, i.val < pref.length →
      indicators.intBits[i].eval ρ.int = 1 →
      out.eval ρ.int = flags[i].eval ρ.int
  case vc1 => simp at *
  case vc2 =>
    rename_i _ hinv
    intro i hone
    exact hinv i (by simp) hone
  case vc3 =>
    rename_i pref cur suff hsplit _ hprev
    have hcur16 : cur < 16 := by
      simp at hsplit
      grind
    let fi : Fin 16 := ⟨cur, hcur16⟩
    rcases hbit fi with hz | ho
    · have hz' : indicators.intBits[cur].eval ρ.int = 0 := by
        simpa [fi] using hz
      simp [hz']
    · have ho' : indicators.intBits[cur].eval ρ.int = 1 := by
        simpa [fi] using ho
      simp only [LC.eval_sub, LC.eval_zero, ho', one_mul]
      exact sub_eq_zero.mpr (heq fi (by simpa [fi] using ho'))
  case vc4 =>
    rename_i pref cur suff hsplit _ hprev i hi hone
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i.val < pref.length
    · exact hprev i hlt hone
    · have hieq : i.val = cur := by
        have hcur : cur = pref.length := by
          simp at hsplit
          grind
        omega
      subst cur
      rw [heq i hone]

@[spec] theorem lookupFlag_sound {digit : LC ℤ} {indicators : U 16}
    {flags : Vector (LC ℤ) 16} :
    ⦃True⦄ Sound.interp ρ (lookupFlag digit indicators flags)
    ⦃fun out => LookupFlagSpec ρ indicators flags out⦄ := by
  unfold lookupFlag
  vcgen

@[spec] theorem lookupFlag_complete {digit : LC ℤ}
    {indicators : U 16} {flags : Vector (LC ℤ) 16}
    (hd0 : 0 ≤ digit.eval ρ.int) (hdlt : digit.eval ρ.int < 16)
    (hindicators : IndicatorsSpec ρ digit indicators)
    (hflags : ∀ i : Fin 16, flags[i].eval ρ.int = 0 ∨
      flags[i].eval ρ.int = 1) :
    ⦃True⦄ Complete.interp ρ (lookupFlag digit indicators flags)
    ⦃fun out => LookupFlagSpec ρ indicators flags out ∧
      (out.eval ρ.int = 0 ∨ out.eval ρ.int = 1)⦄ := by
  unfold lookupFlag
  vcgen
  let chosen : Fin 16 := ⟨(digit.eval ρ.int).toNat,
    (Int.toNat_lt hd0).2 hdlt⟩
  let values : Array Int := #[flags[0].eval ρ.int, flags[1].eval ρ.int,
    flags[2].eval ρ.int, flags[3].eval ρ.int, flags[4].eval ρ.int,
    flags[5].eval ρ.int, flags[6].eval ρ.int, flags[7].eval ρ.int,
    flags[8].eval ρ.int, flags[9].eval ρ.int, flags[10].eval ρ.int,
    flags[11].eval ρ.int, flags[12].eval ρ.int, flags[13].eval ρ.int,
    flags[14].eval ρ.int, flags[15].eval ρ.int]
  let bitValue : Bool := flags[chosen].eval ρ.int = 1
  let bits : Vector Bool 1 := #v[bitValue]
  have hdNat : (digit.eval ρ.int).toNat < 16 :=
    (Int.toNat_lt hd0).2 hdlt
  have hvalues (i : Fin 16) : values[i.val] = flags[i].eval ρ.int := by
    fin_cases i <;> rfl
  have hget : values[(digit.eval ρ.int).toNat]! =
      flags[chosen].eval ρ.int := by
    rw [getElem!_pos values _ (by simpa [values] using hdNat)]
    exact hvalues chosen
  refine ⟨bits, ?_, ?_⟩
  · simp [WF.interpHint, WF.evalArgs, lookupFlagHint, lookupArgs,
      bits, bitValue, values, hget]
  · have houtFacts (out : LC ℤ)
        (hout : out.eval ρ.int =
          (LC.eval ρ.bool (Vector.map LC.ofConst #v[bitValue])[0]).toInt) :
        (∀ i : Fin 16, indicators.intBits[i].eval ρ.int = 1 →
          out.eval ρ.int = flags[i].eval ρ.int) ∧
        (out.eval ρ.int = 0 ∨ out.eval ρ.int = 1) := by
      have hout' : out.eval ρ.int = bitValue.toInt := by
        simpa using hout
      have houtVal : out.eval ρ.int = flags[chosen].eval ρ.int := by
        rw [hout']
        rcases hflags chosen with h0 | h1
        · have h0' : flags[chosen].eval ρ.int = 0 := h0
          simp only [bitValue, h0']
          rfl
        · have h1' : flags[chosen].eval ρ.int = 1 := h1
          simp only [bitValue, h1', decide_true]
          rfl
      constructor
      · intro i hi
        rcases hindicators.2 with ⟨selected, _, hdigit, hunique⟩
        have hisel := hunique i hi
        have hchosen : selected = chosen := by
          apply Fin.eq_of_val_eq
          dsimp [chosen]
          omega
        rw [hisel, hchosen]
        exact houtVal
      · exact houtVal ▸ hflags chosen
    apply wp_of_triple
    vcgen
    case vc1 =>
      rename_i out hout _
      exact (houtFacts out hout).2
    case vc2 => exact hindicators.1
    case vc3 =>
      rename_i hout i hi
      exact (houtFacts value hout).1 i hi

@[spec] theorem lookupPoint_sound {digit : LC ℤ}
    {table : Vector P256.AffineSlope.Point 16}
    {q : P256.Reference.Point}
    (htable : ∀ i : Fin 16,
      P256.Reference.NormalizedRep ρ table[i] (i.val • q)) :
    ⦃True⦄ Sound.interp ρ (lookupPoint digit table)
    ⦃fun out => ∃ i : Fin 16, digit.eval ρ.int = i.val ∧
      P256.Reference.NormalizedRep ρ out (i.val • q)⦄ := by
  unfold lookupPoint
  vcgen
  rename_i indicators hi X hX Y hY hinfinity
  rcases hi.2 with ⟨i, hone, hdigit, _⟩
  refine ⟨i, hdigit, ?_⟩
  have hxi : Modular.Lazy.evalZMod P256.base X ρ =
      Modular.Lazy.evalZMod P256.base table[i].X ρ := by
    simpa using hX i hone
  have hyi : Modular.Lazy.evalZMod P256.base Y ρ =
      Modular.Lazy.evalZMod P256.base table[i].Y ρ := by
    simpa using hY i hone
  have hfi : a.eval ρ.int = table[i].infinity.eval ρ.int := by
    simpa using hinfinity i hone
  rcases htable i with ⟨⟨hbit, hcoordinates⟩, hnormalized⟩
  constructor
  · unfold P256.Reference.Represents
    constructor
    · rw [hfi]
      exact hbit
    · unfold P256.Reference.circuitCoordinates at hcoordinates ⊢
      rw [hfi, hxi, hyi]
      exact hcoordinates
  · intro hzero
    have hzeroCoordinates := hnormalized hzero
    exact ⟨hxi.trans hzeroCoordinates.1, hyi.trans hzeroCoordinates.2⟩


@[spec] theorem lookupPoint_complete {digit : LC ℤ}
    {table : Vector P256.AffineSlope.Point 16}
    {q : P256.Reference.Point}
    (hd0 : 0 ≤ digit.eval ρ.int) (hdlt : digit.eval ρ.int < 16)
    (htableValid : ∀ i : Fin 16, table[i].Valid ρ)
    (htable : ∀ i : Fin 16,
      P256.Reference.NormalizedRep ρ table[i] (i.val • q)) :
    ⦃True⦄ Complete.interp ρ (lookupPoint digit table)
    ⦃fun out => out.Valid ρ ∧ ∃ i : Fin 16,
      digit.eval ρ.int = i.val ∧
        P256.Reference.NormalizedRep ρ out (i.val • q)⦄ := by
  unfold lookupPoint
  vcgen
  vcgen_trivial
  case vc1 =>
    rename_i indicators hi X hX Y hY hinfinity
    exact ⟨hX.2.2.2, hX.2.1, hX.2.2.1,
      hY.2.2.2, hY.2.1, hY.2.2.1, hinfinity.2⟩
  case vc2 =>
    rename_i indicators hi X hX Y hY hinfinity
    rcases hi.2 with ⟨i, hone, hdigit, _⟩
    have hxi : Modular.Lazy.evalZMod P256.base X ρ =
        Modular.Lazy.evalZMod P256.base table[i].X ρ := by
      simpa using hX.1 i hone
    have hyi : Modular.Lazy.evalZMod P256.base Y ρ =
        Modular.Lazy.evalZMod P256.base table[i].Y ρ := by
      simpa using hY.1 i hone
    have hfi : value.eval ρ.int = table[i].infinity.eval ρ.int := by
      simpa using hinfinity.1 i hone
    rcases htable i with ⟨⟨hbit, hcoordinates⟩, hnormalized⟩
    refine ⟨i, hdigit, ?_⟩
    constructor
    · unfold P256.Reference.Represents
      constructor
      · rw [hfi]
        exact hbit
      · unfold P256.Reference.circuitCoordinates at hcoordinates ⊢
        rw [hfi, hxi, hyi]
        exact hcoordinates
    · intro hzero
      have hzeroCoordinates := hnormalized hzero
      exact ⟨hxi.trans hzeroCoordinates.1,
        hyi.trans hzeroCoordinates.2⟩
  case vc6 =>
    rename_i i
    simpa using (htableValid i).2.2.2.2.2.2
  case vc10 =>
    rename_i i
    simpa using ⟨(htableValid i).2.2.2.2.1,
      (htableValid i).2.2.2.2.2.1⟩
  case vc13 =>
    rename_i i
    simpa using ⟨(htableValid i).2.1, (htableValid i).2.2.1⟩

@[spec] theorem lookupGeneratorByte_sound {digit : LC ℤ} :
    ⦃True⦄ Sound.interp ρ (lookupGeneratorByte digit)
    ⦃fun out => ∃ i : Fin 256, digit.eval ρ.int = i.val ∧
      P256.Reference.NormalizedRep ρ out
        (i.val • P256.Reference.generator)⦄ := by
  unfold lookupGeneratorByte
  dsimp only
  vcgen
  rename U 256 => indicators
  rename_i hi
  rcases hi.2 with ⟨i, hone, hdigit, hunique⟩
  refine ⟨i, hdigit, ?_⟩
  constructor
  · unfold P256.Reference.Represents P256.Reference.circuitCoordinates
    constructor
    · have hbit := hi.1 (0 : Fin 256)
      cases hb : indicators.bits.bitsLE[(0 : Fin 256)].eval ρ.bool <;>
        rw [hb] at hbit <;> simp at hbit
      · exact Or.inl hbit
      · exact Or.inr hbit
    · by_cases hi0 : i.val = 0
      · have hieq : i = 0 := Fin.eq_of_val_eq hi0
        subst i
        simp only [P256.Reference.coordinates, ite_eq_left (by simpa using hone)]
        rfl
      · have hzero : indicators.intBits[0].eval ρ.int = 0 := by
          have hbit := hi.1 (0 : Fin 256)
          have hcases : indicators.intBits[0].eval ρ.int = 0 ∨
              indicators.intBits[0].eval ρ.int = 1 := by
            cases hb : indicators.bits.bitsLE[(0 : Fin 256)].eval ρ.bool <;>
              rw [hb] at hbit <;> simp at hbit
            · exact Or.inl hbit
            · exact Or.inr hbit
          exact hcases.resolve_right fun h => by
            have := hunique 0 h
            omega
        rw [ite_eq_right (show indicators.intBits[0].eval ρ.int ≠ 1 by omega)]
        have hnonzero := Reference.Aux.generator_nsmul_ne_zero hi0
          (i.isLt.trans (by native_decide : 256 < P256.scalarModulus))
        rcases hpoint : i.val • P256.Reference.generator with _ | ⟨x, y, hxy⟩
        · exact (hnonzero hpoint).elim
        · simp only [P256.Reference.coordinates]
          congr 1
          · unfold Modular.Lazy.evalZMod
            simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
            rw [show (∑ j : Fin 256, (generatorByteX[j] : ℤ) *
                indicators.intBits[j].eval ρ.int) = generatorByteX[i] by
              exact Aux.sum_mul_oneHot _ _ i hone fun j hji => by
                have hbit := hi.1 j
                cases hb : indicators.bits.bitsLE[j].eval ρ.bool <;>
                  rw [hb] at hbit <;> simp at hbit
                · exact hbit
                · exact (hji (hunique j hbit)).elim]
            rw [Aux.generatorByteX_get, hpoint]
            exact ZMod.natCast_zmod_val x
          · unfold Modular.Lazy.evalZMod
            simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
            rw [show (∑ j : Fin 256, (generatorByteY[j] : ℤ) *
                indicators.intBits[j].eval ρ.int) = generatorByteY[i] by
              exact Aux.sum_mul_oneHot _ _ i hone fun j hji => by
                have hbit := hi.1 j
                cases hb : indicators.bits.bitsLE[j].eval ρ.bool <;>
                  rw [hb] at hbit <;> simp at hbit
                · exact hbit
                · exact (hji (hunique j hbit)).elim]
            rw [Aux.generatorByteY_get, hpoint]
            exact ZMod.natCast_zmod_val y
  · intro hpointZero
    have hi0 : i.val = 0 := by
      by_contra hi0
      exact Reference.Aux.generator_nsmul_ne_zero hi0
        (i.isLt.trans (by native_decide : 256 < P256.scalarModulus))
        hpointZero
    have hieq : i = 0 := Fin.eq_of_val_eq hi0
    subst i
    have hzero : ∀ j : Fin 256, j ≠ 0 →
        indicators.intBits[j].eval ρ.int = 0 := by
      intro j hj
      have hbit := hi.1 j
      cases hb : indicators.bits.bitsLE[j].eval ρ.bool <;>
        rw [hb] at hbit <;> simp at hbit
      · exact hbit
      · exact (hj (hunique j hbit)).elim
    constructor
    · unfold Modular.Lazy.evalZMod
      simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
      rw [Aux.sum_mul_oneHot _ _ 0 (by simpa using hone) hzero]
      rw [Aux.generatorByteX_get]
      norm_num [Reference.xNat]
    · unfold Modular.Lazy.evalZMod
      simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
      rw [Aux.sum_mul_oneHot _ _ 0 (by simpa using hone) hzero]
      rw [Aux.generatorByteY_get]
      norm_num [Reference.yNat]

@[spec] theorem lookupGeneratorByte_complete {digit : LC ℤ}
    (hd0 : 0 ≤ digit.eval ρ.int) (hdlt : digit.eval ρ.int < 256) :
    ⦃True⦄ Complete.interp ρ (lookupGeneratorByte digit)
    ⦃fun out => out.Valid ρ ∧ ∃ i : Fin 256,
      digit.eval ρ.int = i.val ∧
        P256.Reference.NormalizedRep ρ out
          (i.val • P256.Reference.generator)⦄ := by
  unfold lookupGeneratorByte
  dsimp only
  vcgen
  vcgen_trivial
  all_goals
    rename U 256 => indicators
    rename_i hi
    rcases hi.2 with ⟨i, hone, hdigit, hunique⟩
    have hbit (j : Fin 256) :
        indicators.intBits[j].eval ρ.int = 0 ∨
          indicators.intBits[j].eval ρ.int = 1 := by
      have hj := hi.1 j
      cases hb : indicators.bits.bitsLE[j].eval ρ.bool <;>
        rw [hb] at hj <;> simp at hj
      · exact Or.inl hj
      · exact Or.inr hj
    have hzero (j : Fin 256) (hji : j ≠ i) :
        indicators.intBits[j].eval ρ.int = 0 :=
      (hbit j).resolve_right fun hj => hji (hunique j hj)
    have hxval :
        (∑ j : Fin 256, (generatorByteX[j] : ℤ) *
          indicators.intBits[j].eval ρ.int) = generatorByteX[i] :=
      Aux.sum_mul_oneHot _ _ i hone hzero
    have hyval :
        (∑ j : Fin 256, (generatorByteY[j] : ℤ) *
          indicators.intBits[j].eval ρ.int) = generatorByteY[i] :=
      Aux.sum_mul_oneHot _ _ i hone hzero
    have hxnonneg : 0 ≤ (generatorByteX[i] : ℤ) := by omega
    have hynonneg : 0 ≤ (generatorByteY[i] : ℤ) := by omega
    have hxlt : (generatorByteX[i] : ℤ) < P256.base.modulus := by
      rw [Aux.generatorByteX_get]
      rcases hpoint : i.val • P256.Reference.generator with _ | ⟨x, y, hxy⟩
      · simp [Reference.xNat]
        exact_mod_cast P256.base.positive
      · simp only [Reference.xNat]
        exact_mod_cast x.val_lt
    have hylt : (generatorByteY[i] : ℤ) < P256.base.modulus := by
      rw [Aux.generatorByteY_get]
      rcases hpoint : i.val • P256.Reference.generator with _ | ⟨x, y, hxy⟩
      · simp [Reference.yNat]
        exact_mod_cast P256.base.positive
      · simp only [Reference.yNat]
        exact_mod_cast y.val_lt
    let xLC : LC ℤ := ∑ j : Fin 256,
      generatorByteX[j] • indicators.intBits[j]
    let yLC : LC ℤ := ∑ j : Fin 256,
      generatorByteY[j] • indicators.intBits[j]
    have hXValid :
        ({ intVal := xLC, bound := 2 } : P256.AffineSlope.Rep).Valid ρ := by
      unfold Modular.Lazy.Rep.Valid
      simp only [xLC, LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
      rw [hxval]
      refine ⟨hxnonneg, hxlt.trans ?_⟩
      have hp : (0 : ℤ) < P256.base.modulus := by
        exact_mod_cast P256.base.positive
      push_cast
      omega
    have hYValid :
        ({ intVal := yLC, bound := 2 } : P256.AffineSlope.Rep).Valid ρ := by
      unfold Modular.Lazy.Rep.Valid
      simp only [yLC, LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
      rw [hyval]
      refine ⟨hynonneg, hylt.trans ?_⟩
      have hp : (0 : ℤ) < P256.base.modulus := by
        exact_mod_cast P256.base.positive
      push_cast
      omega
    have hxLClt : xLC.eval ρ.int < P256.base.modulus := by
      simp only [xLC, LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
      rw [hxval]
      exact hxlt
    have hyLClt : yLC.eval ρ.int < P256.base.modulus := by
      simp only [yLC, LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
      rw [hyval]
      exact hylt
  case vc1 =>
    unfold P256.AffineSlope.Point.Valid
    dsimp only
    constructor
    · rfl
    constructor
    · exact hXValid
    constructor
    · exact hxLClt
    constructor
    · rfl
    constructor
    · exact hYValid
    constructor
    · exact hyLClt
    · exact hbit 0
  case vc2 =>
    refine ⟨i, hdigit, ?_⟩
    constructor
    · unfold P256.Reference.Represents
      constructor
      · exact hbit 0
      · unfold P256.Reference.circuitCoordinates
        by_cases hi0 : i.val = 0
        · have hieq : i = 0 := Fin.eq_of_val_eq hi0
          subst i
          simp only [P256.Reference.coordinates,
            ite_eq_left (by simpa using hone)]
          constructor
        · have hzero0 : indicators.intBits[0].eval ρ.int = 0 :=
            hzero 0 (by
              intro h
              apply hi0
              exact (congrArg Fin.val h).symm)
          rw [ite_eq_right (show indicators.intBits[0].eval ρ.int ≠ 1 by
            omega)]
          have hnonzero := Reference.Aux.generator_nsmul_ne_zero hi0
            (i.isLt.trans
              (by native_decide : 256 < P256.scalarModulus))
          rcases hpoint : i.val • P256.Reference.generator with
            _ | ⟨x, y, hxy⟩
          · exact (hnonzero hpoint).elim
          · simp only [P256.Reference.coordinates]
            congr 1
            · unfold Modular.Lazy.evalZMod
              simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
              rw [hxval, Aux.generatorByteX_get, hpoint]
              exact ZMod.natCast_zmod_val x
            · unfold Modular.Lazy.evalZMod
              simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
              rw [hyval, Aux.generatorByteY_get, hpoint]
              exact ZMod.natCast_zmod_val y
    · intro hpointZero
      have hi0 : i.val = 0 := by
        by_contra hi0
        exact Reference.Aux.generator_nsmul_ne_zero hi0
          (i.isLt.trans
            (by native_decide : 256 < P256.scalarModulus)) hpointZero
      have hieq : i = 0 := Fin.eq_of_val_eq hi0
      subst i
      constructor
      · unfold Modular.Lazy.evalZMod
        simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
        rw [hxval, Aux.generatorByteX_get]
        norm_num [Reference.xNat]
      · unfold Modular.Lazy.evalZMod
        simp only [LC.eval_sum, LC.eval_nsmul, nsmul_eq_mul]
        rw [hyval, Aux.generatorByteY_get]
        norm_num [Reference.yNat]

@[spec] theorem doubleStep_sound {P : P256.AffineSlope.Point}
    {p : P256.Reference.Point} {k : Nat}
    (hP : P256.Reference.NormalizedRep ρ P (k • p)) :
    ⦃True⦄ Sound.interp ρ (doubleStep k P)
    ⦃fun out => P256.Reference.NormalizedRep ρ out ((k + k) • p)⦄ := by
  unfold doubleStep
  exact Triple.intro (Triple.entails_wp_of_pre_post
    (P256.AffineSlope.doubleComplete_sound_mathlib hP)
    (fun _ => trivial)
    (fun _ h => by simpa only [add_nsmul] using h))

@[spec] theorem doubleStep_complete {P : P256.AffineSlope.Point}
    {p : P256.Reference.Point} {k : Nat}
    (hvalid : P.Valid ρ)
    (hP : P256.Reference.NormalizedRep ρ P p)
    (horder : P256.scalarModulus • p = 0) :
    ⦃True⦄ Complete.interp ρ (doubleStep k P)
    ⦃fun out => out.Valid ρ ∧
      P256.Reference.NormalizedRep ρ out (p + p)⦄ := by
  unfold doubleStep
  exact P256.AffineSlope.doubleComplete_complete_mathlib hvalid hP
    (Reference.Aux.no_two_torsion_of_order horder)

private theorem complete_of_pure_pre {alpha : Type} {P : Prop}
    {c : Circuit alpha} {Q : alpha → Prop}
    (h : P → ⦃True⦄ Complete.interp ρ c ⦃Q⦄) :
    ⦃P⦄ Complete.interp ρ c ⦃Q⦄ :=
  ⟨fun hP => (h hP).le_wp trivial⟩

@[spec] theorem doublePair_sound {P : P256.AffineSlope.Point}
    {p : P256.Reference.Point}
    (hP : P256.Reference.NormalizedRep ρ P p) :
  ⦃True⦄ Sound.interp ρ (doublePair P)
    ⦃fun out => P256.Reference.NormalizedRep ρ out (4 • p)⦄ := by
  unfold doublePair
  vcgen
  case vc3 => exact p
  case vc2 => simpa using hP
  case vc1 =>
    rename_i h
    simpa [two_nsmul] using h


@[spec] theorem doublePair_complete {P : P256.AffineSlope.Point}
    {p : P256.Reference.Point}
    (hvalid : P.Valid ρ)
    (hP : P256.Reference.NormalizedRep ρ P p)
    (horder : P256.scalarModulus • p = 0) :
    ⦃True⦄ Complete.interp ρ (doublePair P)
    ⦃fun out => out.Valid ρ ∧
      P256.Reference.NormalizedRep ρ out (4 • p)⦄ := by
  unfold doublePair
  vcgen
  case vc8 => exact hP
  case vc7 => exact hvalid
  case vc9 => exact horder
  case vc3 => exact ‹_ ∧ _›.1
  case vc4 => exact ‹_ ∧ _›.2
  case vc5 => exact Reference.Aux.order_add horder horder
  case vc1 =>
    rename_i _ _ h
    exact h.1
  case vc2 =>
    rename_i _ _ h
    have h2 := h.2
    rw [show (4 : ℕ) • p = p + p + (p + p) by abel]
    exact h2


@[spec] theorem doubleFour_sound {P : P256.AffineSlope.Point}
    {p : P256.Reference.Point}
    (hP : P256.Reference.NormalizedRep ρ P p) :
  ⦃True⦄ Sound.interp ρ (doubleFour P)
    ⦃fun out => P256.Reference.NormalizedRep ρ out (16 • p)⦄ := by
  unfold doubleFour
  vcgen
  case vc4 => exact hP
  case vc2 => exact ‹_›
  case vc1 =>
    rename_i _ _ h
    simpa [smul_smul] using h


@[spec] theorem doubleFour_complete {P : P256.AffineSlope.Point}
    {p : P256.Reference.Point}
    (hvalid : P.Valid ρ)
    (hP : P256.Reference.NormalizedRep ρ P p)
    (horder : P256.scalarModulus • p = 0) :
    ⦃True⦄ Complete.interp ρ (doubleFour P)
    ⦃fun out => out.Valid ρ ∧
      P256.Reference.NormalizedRep ρ out (16 • p)⦄ := by
  unfold doubleFour
  vcgen
  case vc8 => exact hP
  case vc7 => exact hvalid
  case vc9 => exact horder
  case vc3 => exact ‹_ ∧ _›.1
  case vc4 => exact ‹_ ∧ _›.2
  case vc5 => exact Reference.Aux.order_nsmul horder 4
  case vc1 =>
    rename_i _ _ h
    exact h.1
  case vc2 =>
    rename_i _ _ h
    simpa [smul_smul] using h.2


def byteValue (ρ : WF.Valuation) (k : P256.Fn) (i : Nat) : Nat :=
  (BitVec.extractLsb' (248 - 8 * i) 8 (k.val.eval ρ)).toNat

def digitValue (ρ : WF.Valuation) (k : P256.Fn) (i : Nat) : Nat :=
  (BitVec.extractLsb' (252 - 4 * i) 4 (k.val.eval ρ)).toNat

def JointStepPoint (ρ : WF.Valuation) (u1 u2 : P256.Fn) (i : Nat)
    (acc q : P256.Reference.Point) : P256.Reference.Point :=
  256 • acc +
    (16 * digitValue ρ u2 (2 * i) + digitValue ρ u2 (2 * i + 1)) • q +
    byteValue ρ u1 i • P256.Reference.generator

def JointTermsSpec (rho : WF.Valuation) (u1 u2 : P256.Fn) (i : Nat)
    (q : P256.Reference.Point) (terms : JointTerms) : Prop :=
  P256.Reference.NormalizedRep rho terms.qhi
      (digitValue rho u2 (2 * i) • q) ∧
    P256.Reference.NormalizedRep rho terms.qlo
      (digitValue rho u2 (2 * i + 1) • q) ∧
    P256.Reference.NormalizedRep rho terms.g
      (byteValue rho u1 i • P256.Reference.generator)

/-- `vcgen` normalizes the hypotheses it introduces up to reducible unfolding, which turns
`Nat.cast` into the raw `NatCast.natCast` that `omega` does not recognize. This folds it back. -/
private theorem natCast_eq_cast {R : Type} [NatCast R] (n : ℕ) :
    (NatCast.natCast n : R) = (n : R) := rfl

@[spec] theorem selectJointTerms_sound {u1 u2 : P256.Fn}
    {qTable : Vector P256.AffineSlope.Point 16}
    {i : Nat} {hi : i < 32} {q : P256.Reference.Point}
    (hu1 : u1.val.Valid ρ) (hu2 : u2.val.Valid ρ)
    (htable : ∀ j : Fin 16,
      P256.Reference.NormalizedRep ρ qTable[j] (j.val • q)) :
    ⦃True⦄ Sound.interp ρ (selectJointTerms u1 u2 qTable i hi)
    ⦃fun terms => JointTermsSpec ρ u1 u2 i q terms⦄ := by
  unfold selectJointTerms
  dsimp only
  vcgen
  vcgen_trivial
  case vc1 =>
    rename_i d1 hd1 d2hi hd2hi d2lo hd2lo qhi hqhi qlo hqlo hg
    rcases hqhi with ⟨jhi, hjhi, hqhi⟩
    rcases hqlo with ⟨jlo, hjlo, hqlo⟩
    rcases hg with ⟨jg, hjg, hg⟩
    unfold JointTermsSpec
    have hjhi' : jhi.val = digitValue ρ u2 (2 * i) := by
      unfold digitValue
      unfold WindowDigitSpec at hd2hi
      simp only [natCast_eq_cast] at *
      omega
    have hjlo' : jlo.val = digitValue ρ u2 (2 * i + 1) := by
      unfold digitValue
      unfold WindowDigitSpec at hd2lo
      simp only [natCast_eq_cast] at *
      omega
    have hjg' : jg.val = byteValue ρ u1 i := by
      unfold byteValue
      unfold WindowByteSpec at hd1
      simp only [natCast_eq_cast] at *
      omega
    simpa only [hjhi', hjlo', hjg'] using And.intro hqhi (And.intro hqlo hg)
  case vc2 | vc4 => exact htable _


@[spec] theorem selectJointTerms_complete {u1 u2 : P256.Fn}
    {qTable : Vector P256.AffineSlope.Point 16}
    {i : Nat} {hi : i < 32} {q : P256.Reference.Point}
    (hu1 : u1.val.Valid ρ) (hu2 : u2.val.Valid ρ)
    (htableValid : ∀ j : Fin 16, qTable[j].Valid ρ)
    (htable : ∀ j : Fin 16,
      P256.Reference.NormalizedRep ρ qTable[j] (j.val • q)) :
    ⦃True⦄ Complete.interp ρ
      (selectJointTerms u1 u2 qTable i hi)
    ⦃fun terms => terms.qhi.Valid ρ ∧ terms.qlo.Valid ρ ∧
      terms.g.Valid ρ ∧ JointTermsSpec ρ u1 u2 i q terms⦄ := by
  unfold selectJointTerms
  dsimp only
  vcgen
  vcgen_trivial
  case vc4 =>
    rename_i d1 hd1 d2hi hd2hi d2lo hd2lo qhi hqhi qlo hqlo hg
    replace hqhi := hqhi.2
    replace hqlo := hqlo.2
    replace hg := hg.2
    rcases hqhi with ⟨jhi, hjhi, hqhi⟩
    rcases hqlo with ⟨jlo, hjlo, hqlo⟩
    rcases hg with ⟨jg, hjg, hg⟩
    unfold JointTermsSpec
    have hjhi' : jhi.val = digitValue ρ u2 (2 * i) := by
      unfold digitValue
      unfold WindowDigitSpec at hd2hi
      simp only [natCast_eq_cast] at *
      omega
    have hjlo' : jlo.val = digitValue ρ u2 (2 * i + 1) := by
      unfold digitValue
      unfold WindowDigitSpec at hd2lo
      simp only [natCast_eq_cast] at *
      omega
    have hjg' : jg.val = byteValue ρ u1 i := by
      unfold byteValue
      unfold WindowByteSpec at hd1
      simp only [natCast_eq_cast] at *
      omega
    simpa only [hjhi', hjlo', hjg'] using And.intro hqhi (And.intro hqlo hg)
  all_goals first
    | exact WindowByteSpec.nonneg (by with_reducible assumption)
    | exact WindowByteSpec.lt (by with_reducible assumption)
    | exact WindowDigitSpec.nonneg (by with_reducible assumption)
    | exact WindowDigitSpec.lt (by with_reducible assumption)
    | exact htableValid _
    | exact htable _


private theorem sound_of_pure_pre {alpha : Type} {P : Prop}
    {c : Circuit alpha} {Q : alpha → Prop}
    (h : P → ⦃True⦄ Sound.interp ρ c ⦃Q⦄) :
    ⦃P⦄ Sound.interp ρ c ⦃Q⦄ :=
  ⟨fun hP => (h hP).le_wp trivial⟩

@[spec] theorem accumulateJoint_sound {acc : P256.AffineSlope.Point}
    {terms : JointTerms} {accPoint qhi qlo g : P256.Reference.Point}
    (hacc : P256.Reference.NormalizedRep ρ acc accPoint)
    (hqhi : P256.Reference.NormalizedRep ρ terms.qhi qhi)
    (hqlo : P256.Reference.NormalizedRep ρ terms.qlo qlo)
    (hg : P256.Reference.NormalizedRep ρ terms.g g) :
    ⦃True⦄ Sound.interp ρ (accumulateJoint acc terms)
    ⦃fun out => P256.Reference.NormalizedRep ρ out
      (256 • accPoint + 16 • qhi + qlo + g)⦄ := by
  unfold accumulateJoint
  rw [Sound.interp_bind]
  apply Triple.bind _ _ (fun acc16 =>
    P256.Reference.NormalizedRep ρ acc16 (16 • accPoint))
  case hx => exact doubleFour_sound hacc
  case hf =>
    intro acc16
    apply sound_of_pure_pre
    intro hacc16
    rw [Sound.interp_bind]
    apply Triple.bind _ _ (fun accHi =>
      P256.Reference.NormalizedRep ρ accHi
        (16 • accPoint + qhi))
    case hx =>
      exact P256.AffineSlope.addComplete_sound_normalized hacc16 hqhi
    case hf =>
      intro accHi
      apply sound_of_pure_pre
      intro haccHi
      rw [Sound.interp_bind]
      apply Triple.bind _ _ (fun acc256 =>
        P256.Reference.NormalizedRep ρ acc256
          (16 • (16 • accPoint + qhi)))
      case hx => exact doubleFour_sound haccHi
      case hf =>
        intro acc256
        apply sound_of_pure_pre
        intro hacc256
        rw [Sound.interp_bind]
        apply Triple.bind _ _ (fun accQ =>
          P256.Reference.NormalizedRep ρ accQ
            (16 • (16 • accPoint + qhi) + qlo))
        case hx =>
          exact P256.AffineSlope.addComplete_sound_normalized hacc256 hqlo
        case hf =>
          intro accQ
          apply sound_of_pure_pre
          intro haccQ
          exact Triple.intro (Triple.entails_wp_of_pre_post
            (P256.AffineSlope.addComplete_sound_normalized haccQ hg)
            (fun _ => trivial)
            (fun _ hout => by
            have hn : 16 • (16 • accPoint) = 256 • accPoint := by
              rw [← mul_nsmul]
            have heq : 16 • (16 • accPoint + qhi) + qlo + g =
                256 • accPoint + 16 • qhi + qlo + g := by
              rw [nsmul_add, hn]
            rw [heq] at hout
            exact hout))

@[spec] theorem accumulateJoint_complete {acc : P256.AffineSlope.Point}
    {terms : JointTerms} {accPoint qhi qlo g : P256.Reference.Point}
    (haccValid : acc.Valid ρ)
    (hqhiValid : terms.qhi.Valid ρ)
    (hqloValid : terms.qlo.Valid ρ)
    (hgValid : terms.g.Valid ρ)
    (hacc : P256.Reference.NormalizedRep ρ acc accPoint)
    (hqhi : P256.Reference.NormalizedRep ρ terms.qhi qhi)
    (hqlo : P256.Reference.NormalizedRep ρ terms.qlo qlo)
    (hg : P256.Reference.NormalizedRep ρ terms.g g)
    (haccOrder : P256.scalarModulus • accPoint = 0)
    (hqhiOrder : P256.scalarModulus • qhi = 0)
    (hqloOrder : P256.scalarModulus • qlo = 0)
    (_hgOrder : P256.scalarModulus • g = 0) :
    ⦃True⦄ Complete.interp ρ (accumulateJoint acc terms)
    ⦃fun out => out.Valid ρ ∧ P256.Reference.NormalizedRep ρ out
      (256 • accPoint + 16 • qhi + qlo + g)⦄ := by
  unfold accumulateJoint
  rw [Complete.interp_bind]
  apply Triple.bind _ _ (fun acc16 => acc16.Valid ρ ∧
    P256.Reference.NormalizedRep ρ acc16 (16 • accPoint))
  case hx => exact doubleFour_complete haccValid hacc haccOrder
  case hf =>
    intro acc16
    apply complete_of_pure_pre
    rintro ⟨hacc16Valid, hacc16⟩
    rw [Complete.interp_bind]
    apply Triple.bind _ _ (fun accHi => accHi.Valid ρ ∧
      P256.Reference.NormalizedRep ρ accHi (16 • accPoint + qhi))
    case hx =>
      exact P256.AffineSlope.addComplete_complete_mathlib
        hacc16Valid hqhiValid hacc16 hqhi
        (Reference.Aux.no_two_torsion_of_order
          (Reference.Aux.order_nsmul haccOrder 16))
    case hf =>
      intro accHi
      apply complete_of_pure_pre
      rintro ⟨haccHiValid, haccHi⟩
      rw [Complete.interp_bind]
      apply Triple.bind _ _ (fun acc256 => acc256.Valid ρ ∧
        P256.Reference.NormalizedRep ρ acc256
          (16 • (16 • accPoint + qhi)))
      case hx =>
        exact doubleFour_complete haccHiValid haccHi
          (Reference.Aux.order_add
            (Reference.Aux.order_nsmul haccOrder 16) hqhiOrder)
      case hf =>
        intro acc256
        apply complete_of_pure_pre
        rintro ⟨hacc256Valid, hacc256⟩
        rw [Complete.interp_bind]
        apply Triple.bind _ _ (fun accQ => accQ.Valid ρ ∧
          P256.Reference.NormalizedRep ρ accQ
            (16 • (16 • accPoint + qhi) + qlo))
        case hx =>
          exact P256.AffineSlope.addComplete_complete_mathlib
            hacc256Valid hqloValid hacc256 hqlo
            (Reference.Aux.no_two_torsion_of_order
              (Reference.Aux.order_nsmul
                (Reference.Aux.order_add
                  (Reference.Aux.order_nsmul haccOrder 16) hqhiOrder) 16))
        case hf =>
          intro accQ
          apply complete_of_pure_pre
          rintro ⟨haccQValid, haccQ⟩
          exact Triple.intro (Triple.entails_wp_of_pre_post
            (P256.AffineSlope.addComplete_complete_mathlib
              haccQValid hgValid haccQ hg
              (Reference.Aux.no_two_torsion_of_order
                (Reference.Aux.order_add
                  (Reference.Aux.order_nsmul
                    (Reference.Aux.order_add
                      (Reference.Aux.order_nsmul haccOrder 16)
                      hqhiOrder) 16) hqloOrder)))
            (fun _ => trivial)
            (fun _ hout => ⟨hout.1, by
            have hn : 16 • (16 • accPoint) = 256 • accPoint := by
              rw [← mul_nsmul]
            have heq : 16 • (16 • accPoint + qhi) + qlo + g =
                256 • accPoint + 16 • qhi + qlo + g := by
              rw [nsmul_add, hn]
            rw [heq] at hout
            exact hout.2⟩))

@[spec] theorem jointByteStep_sound {u1 u2 : P256.Fn}
    {qTable : Vector P256.AffineSlope.Point 16}
    {i : Nat} {hi : i < 32} {acc : P256.AffineSlope.Point}
    {accPoint q : P256.Reference.Point}
    (hu1 : u1.val.Valid ρ) (hu2 : u2.val.Valid ρ)
    (hacc : P256.Reference.NormalizedRep ρ acc accPoint)
    (htable : ∀ j : Fin 16,
      P256.Reference.NormalizedRep ρ qTable[j] (j.val • q)) :
    ⦃True⦄ Sound.interp ρ
      (jointByteStep u1 u2 qTable i hi acc)
    ⦃fun out => P256.Reference.NormalizedRep ρ out
      (JointStepPoint ρ u1 u2 i accPoint q)⦄ := by
  unfold jointByteStep
  rw [Sound.interp_bind]
  apply Triple.bind _ _ (fun terms =>
    JointTermsSpec ρ u1 u2 i q terms)
  case hx => exact selectJointTerms_sound hu1 hu2 htable
  case hf =>
    intro terms
    apply sound_of_pure_pre
    intro hterms
    rcases hterms with ⟨hqhi, hqlo, hg⟩
    exact Triple.intro (Triple.entails_wp_of_pre_post
      (accumulateJoint_sound hacc hqhi hqlo hg)
      (fun _ => trivial)
      (fun _ hout => by
      have hmul : 16 • (digitValue ρ u2 (2 * i) • q) =
          (16 * digitValue ρ u2 (2 * i)) • q := by
        rw [show 16 * digitValue ρ u2 (2 * i) =
            digitValue ρ u2 (2 * i) * 16 by omega,
          mul_nsmul]
      rw [hmul] at hout
      unfold JointStepPoint
      simpa only [add_nsmul, add_assoc] using hout))

@[spec] theorem jointByteStep_complete {u1 u2 : P256.Fn}
    {qTable : Vector P256.AffineSlope.Point 16}
    {i : Nat} {hi : i < 32} {acc : P256.AffineSlope.Point}
    {accPoint q : P256.Reference.Point}
    (hu1 : u1.val.Valid ρ) (hu2 : u2.val.Valid ρ)
    (haccValid : acc.Valid ρ)
    (hacc : P256.Reference.NormalizedRep ρ acc accPoint)
    (haccOrder : P256.scalarModulus • accPoint = 0)
    (htableValid : ∀ j : Fin 16, qTable[j].Valid ρ)
    (htable : ∀ j : Fin 16,
      P256.Reference.NormalizedRep ρ qTable[j] (j.val • q))
    (hqOrder : P256.scalarModulus • q = 0) :
    ⦃True⦄ Complete.interp ρ
      (jointByteStep u1 u2 qTable i hi acc)
    ⦃fun out => out.Valid ρ ∧ P256.Reference.NormalizedRep ρ out
      (JointStepPoint ρ u1 u2 i accPoint q)⦄ := by
  unfold jointByteStep
  rw [Complete.interp_bind]
  apply Triple.bind _ _ (fun terms => terms.qhi.Valid ρ ∧
    terms.qlo.Valid ρ ∧ terms.g.Valid ρ ∧
      JointTermsSpec ρ u1 u2 i q terms)
  case hx => exact selectJointTerms_complete hu1 hu2 htableValid htable
  case hf =>
    intro terms
    apply complete_of_pure_pre
    rintro ⟨hqhiValid, hqloValid, hgValid, hqhi, hqlo, hg⟩
    exact Triple.intro (Triple.entails_wp_of_pre_post
      (accumulateJoint_complete haccValid hqhiValid hqloValid hgValid
        hacc hqhi hqlo hg haccOrder
        (Reference.Aux.order_nsmul hqOrder (digitValue ρ u2 (2 * i)))
        (Reference.Aux.order_nsmul hqOrder
          (digitValue ρ u2 (2 * i + 1)))
        (Reference.Aux.order_nsmul Reference.Aux.generator_order
          (byteValue ρ u1 i)))
      (fun _ => trivial)
      (fun _ hout => ⟨hout.1, by
      have hmul : 16 • (digitValue ρ u2 (2 * i) • q) =
          (16 * digitValue ρ u2 (2 * i)) • q := by
        rw [show 16 * digitValue ρ u2 (2 * i) =
            digitValue ρ u2 (2 * i) * 16 by omega,
          mul_nsmul]
      rw [hmul] at hout
      unfold JointStepPoint
      simpa only [add_nsmul, add_assoc] using hout.2⟩))

def JointFoldPoint (rho : WF.Valuation) (u1 u2 : P256.Fn)
    (q : P256.Reference.Point) (indices : List Nat) : P256.Reference.Point :=
  indices.foldl (fun acc i => JointStepPoint rho u1 u2 i acc q) 0

theorem JointStepPoint.order {u1 u2 : P256.Fn} {i : Nat}
    {acc q : P256.Reference.Point}
    (hacc : P256.scalarModulus • acc = 0)
    (hq : P256.scalarModulus • q = 0) :
    P256.scalarModulus • JointStepPoint ρ u1 u2 i acc q = 0 := by
  exact Reference.Aux.order_add
    (Reference.Aux.order_add
      (Reference.Aux.order_nsmul hacc 256)
      (Reference.Aux.order_nsmul hq
        (16 * digitValue ρ u2 (2 * i) +
          digitValue ρ u2 (2 * i + 1))))
    (Reference.Aux.order_nsmul Reference.Aux.generator_order
      (byteValue ρ u1 i))

theorem affineInfinity_valid : P256.AffineSlope.infinity.Valid ρ := by
  have hz : P256.zero.Valid ρ :=
    Modular.ofNat_valid P256.base 0 (by native_decide) (by native_decide)
  exact ⟨rfl, Modular.Lazy.ofElem_valid P256.base hz, hz.2,
    rfl, Modular.Lazy.ofElem_valid P256.base hz, hz.2,
    by simp [P256.AffineSlope.infinity]⟩

@[spec] theorem jointScalarMul_sound {u1 u2 : P256.Fn}
    {Q : P256.Projective} {q : P256.Reference.Point}
    (hu1 : u1.val.Valid ρ) (hu2 : u2.val.Valid ρ)
    (hQ : P256.Reference.Represents ρ
      (P256.AffineSlope.ofElems Q.X Q.Y) q) :
    ⦃True⦄ Sound.interp ρ (jointScalarMul u1 u2 Q)
    ⦃fun out => P256.Reference.NormalizedRep ρ out
      (JointFoldPoint ρ u1 u2 q [:32].toList)⦄ := by
  unfold jointScalarMul WF.foldRange
  dsimp only
  vcgen invariants
  · fun pref _ out => P256.Reference.NormalizedRep ρ out
      (JointFoldPoint ρ u1 u2 q pref)
  case vc10 => exact hQ
  case vc6 =>
    rename_i hprev
    exact hprev
  case vc7 =>
    rename_i htable _ _ _ _ _ _ j
    exact htable j
  case vc4 => exact hu1
  case vc5 => exact hu2
  case vc1 =>
    simp [JointFoldPoint, P256.Reference.NormalizedRep,
      P256.Reference.Represents, P256.Reference.circuitCoordinates,
      P256.Reference.coordinates, P256.AffineSlope.infinity]
  case vc2 =>
    rename_i _ _ h
    simpa using h
  case vc3 =>
    rename_i hstep
    unfold JointFoldPoint at hstep ⊢
    rw [List.foldl_append]
    simpa using hstep

@[spec] theorem jointScalarMul_complete {u1 u2 : P256.Fn}
    {Q : P256.Projective} {q : P256.Reference.Point}
    (hu1 : u1.val.Valid ρ) (hu2 : u2.val.Valid ρ)
    (hQvalid : Q.Valid ρ)
    (hQ : P256.Reference.Represents ρ
      (P256.AffineSlope.ofElems Q.X Q.Y) q)
    (hqOrder : P256.scalarModulus • q = 0) :
    ⦃True⦄ Complete.interp ρ (jointScalarMul u1 u2 Q)
    ⦃fun out => out.Valid ρ ∧ P256.Reference.NormalizedRep ρ out
      (JointFoldPoint ρ u1 u2 q [:32].toList)⦄ := by
  unfold jointScalarMul WF.foldRange
  dsimp only
  vcgen invariants
  · fun pref _ out => out.Valid ρ ∧
      P256.Reference.NormalizedRep ρ out
        (JointFoldPoint ρ u1 u2 q pref) ∧
      P256.scalarModulus •
        JointFoldPoint ρ u1 u2 q pref = 0
  case vc19 => exact hQvalid
  case vc20 => exact hQ
  case vc21 => exact hqOrder
  case vc11 | vc12 | vc13 =>
    rename_i hprev
    first
    | exact hprev.1
    | exact hprev.2.1
    | exact hprev.2.2
  case vc14 | vc15 =>
    rename_i htable _ _ _ _ _ _ j
    first
    | exact (htable j).1
    | exact (htable j).2
  case vc16 => exact hqOrder
  case vc9 => exact hu1
  case vc10 => exact hu2
  case vc1 => exact affineInfinity_valid
  case vc2 =>
    simp [JointFoldPoint, P256.Reference.NormalizedRep,
      P256.Reference.Represents, P256.Reference.circuitCoordinates,
      P256.Reference.coordinates, P256.AffineSlope.infinity]
  case vc3 => simp [JointFoldPoint]
  case vc4 =>
    rename_i _ _ h
    exact h.1
  case vc5 =>
    rename_i _ _ h
    simpa using h.2.1
  case vc6 =>
    rename_i hstep
    exact hstep.1
  case vc7 =>
    rename_i hstep
    unfold JointFoldPoint at hstep ⊢
    rw [List.foldl_append]
    simpa using hstep.2
  case vc8 =>
    rename_i _ _ _ cur _ _ _ hprev _
    unfold JointFoldPoint
    rw [List.foldl_append]
    exact JointStepPoint.order (ρ := ρ) (i := cur) hprev.2.2 hqOrder

def scalarPrefix (rho : WF.Valuation) (k : P256.Fn) (count : Nat) : Nat :=
  (k.val.eval rho).toNat / 2 ^ (256 - 8 * count)

theorem digitPair_eq_byteValue {k : P256.Fn} {i : Nat} (hi : i < 32) :
    16 * digitValue ρ k (2 * i) + digitValue ρ k (2 * i + 1) =
      byteValue ρ k i := by
  unfold digitValue byteValue
  simp only [BitVec.extractLsb'_toNat, Nat.reducePow]
  rw [show 252 - 4 * (2 * i) = (248 - 8 * i) + 4 by omega,
    show 252 - 4 * (2 * i + 1) = 248 - 8 * i by omega,
    Nat.shiftRight_add]
  omega

theorem scalarPrefix_zero (k : P256.Fn) : scalarPrefix ρ k 0 = 0 := by
  unfold scalarPrefix
  norm_num
  exact (k.val.eval ρ).isLt

theorem scalarPrefix_succ {k : P256.Fn} {i : Nat} (hi : i < 32) :
    scalarPrefix ρ k (i + 1) =
      256 * scalarPrefix ρ k i + byteValue ρ k i := by
  unfold scalarPrefix byteValue
  simp only [BitVec.extractLsb'_toNat, Nat.reducePow]
  rw [show 256 - 8 * i = (248 - 8 * i) + 8 by omega,
    show 256 - 8 * (i + 1) = 248 - 8 * i by omega,
    Nat.shiftRight_eq_div_pow, pow_add]
  norm_num
  rw [← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ 256).symm

theorem scalarPrefix_full (k : P256.Fn) :
    scalarPrefix ρ k 32 = (k.val.eval ρ).toNat := by
  simp [scalarPrefix]

private theorem nsmul_commute (m n : Nat) (P : P256.Reference.Point) :
    m • (n • P) = n • (m • P) := by
  rw [← mul_nsmul, ← mul_nsmul, Nat.mul_comm]

theorem JointFoldPoint_range (u1 u2 : P256.Fn)
    (q : P256.Reference.Point) {count : Nat} (hcount : count ≤ 32) :
    JointFoldPoint ρ u1 u2 q (List.range count) =
      scalarPrefix ρ u1 count • P256.Reference.generator +
        scalarPrefix ρ u2 count • q := by
  induction count with
  | zero =>
      simp [JointFoldPoint, scalarPrefix_zero]
  | succ count ih =>
      have hcount32 : count < 32 := by omega
      rw [List.range_succ, JointFoldPoint, List.foldl_append]
      change JointStepPoint ρ u1 u2 count
        (JointFoldPoint ρ u1 u2 q (List.range count)) q = _
      rw [ih (by omega)]
      unfold JointStepPoint
      rw [digitPair_eq_byteValue hcount32,
        scalarPrefix_succ hcount32, scalarPrefix_succ hcount32]
      simp only [nsmul_add, add_nsmul, mul_nsmul]
      rw [nsmul_commute 256 (scalarPrefix ρ u1 count),
        nsmul_commute 256 (scalarPrefix ρ u2 count)]
      abel

theorem JointFoldPoint_full (u1 u2 : P256.Fn)
    (q : P256.Reference.Point) :
    JointFoldPoint ρ u1 u2 q [:32].toList =
      (u1.val.eval ρ).toNat • P256.Reference.generator +
        (u2.val.eval ρ).toNat • q := by
  rw [show [:32].toList = List.range 32 by rfl,
    JointFoldPoint_range u1 u2 q (by omega),
    scalarPrefix_full, scalarPrefix_full]

theorem onCurveZModSpec_of_hasCoordinates {publicKey : Reference.Point}
    {qx qy : P256.Fp}
    (hcoords : Reference.HasCoordinates publicKey
      (Int.castRingHom P256.Reference.Field (qx.val.intVal.eval ρ.int))
      (Int.castRingHom P256.Reference.Field (qy.val.intVal.eval ρ.int))) :
    P256.Projective.Lazy.OnCurveZModSpec ρ qx qy := by
  rcases publicKey with _ | ⟨x, y, hxy⟩
  · simp [Reference.HasCoordinates, P256.Reference.coordinates] at hcoords
  · simp only [Reference.HasCoordinates, P256.Reference.coordinates] at hcoords
    rcases hcoords with ⟨rfl, rfl⟩
    unfold P256.Projective.Lazy.OnCurveZModSpec
    dsimp
    exact (P256.Reference.equation_iff_short _ _).1 hxy.1

theorem fnOne_valid : P256.fnOne.Valid ρ := by
  simpa [P256.fnOne, P256.fnConst] using
    (Modular.ofNat_valid (ρ := ρ) P256.scalar 1
      (by native_decide) (by native_decide))

theorem fnOne_evalNat : P256.fnOne.evalNat ρ = 1 := by
  simpa [P256.fnOne, P256.fnConst] using
    (Modular.ofNat_evalNat (ρ := ρ) P256.scalar 1
      (by native_decide) (by native_decide))

theorem baseOne_valid : P256.one.Valid ρ := by
  simpa [P256.one, P256.fpConst] using
    (Modular.ofNat_valid (ρ := ρ) P256.base 1
      (by native_decide) (by native_decide))

theorem ofElems_represents_of_hasCoordinates {qx qy : P256.Fp}
    {publicKey : Reference.Point}
    (hcoords : Reference.HasCoordinates publicKey
      (Int.castRingHom P256.Reference.Field (qx.val.intVal.eval ρ.int))
      (Int.castRingHom P256.Reference.Field (qy.val.intVal.eval ρ.int))) :
    P256.Reference.Represents ρ (P256.AffineSlope.ofElems qx qy)
      publicKey := by
  unfold P256.Reference.Represents
  constructor
  · simp [P256.AffineSlope.ofElems]
  · unfold P256.Reference.circuitCoordinates
    change (if (0 : ℤ) = 1 then P256.Reference.Coordinates.infinity
      else P256.Reference.Coordinates.finite
        (Int.castRingHom P256.Reference.Field (qx.val.intVal.eval ρ.int))
        (Int.castRingHom P256.Reference.Field (qy.val.intVal.eval ρ.int))) =
      P256.Reference.coordinates publicKey
    rw [ite_eq_right (by norm_num)]
    exact hcoords.symm

theorem elem_evalNat_eq_u_eval {a : P256.Fn} {u : U 256}
    (_ha : a.Valid ρ) (hau : a.val = u) (hu : u.Valid ρ) :
    a.evalNat ρ = (u.eval ρ).toNat := by
  unfold Modular.Elem.evalNat
  rw [hau, U.intVal_eval_eq_eval_toNat u hu]
  simp

theorem elem_evalZMod_eq_cast {a : P256.Fn} (ha : a.Valid ρ) :
    Modular.Lazy.evalElemZMod P256.scalar a ρ =
      (a.evalNat ρ : ZMod P256.scalar.modulus) := by
  unfold Modular.Lazy.evalElemZMod
  rw [← Modular.Elem.evalNat_cast P256.scalar ha]
  rfl

theorem assertMulEqSpec_of_u_mul {a b : P256.Fn} {u v : U 256}
    (ha : a.Valid ρ) (hb : b.Valid ρ)
    (hau : a.val = u) (hbv : b.val = v)
    (hu : u.Valid ρ) (hv : v.Valid ρ)
    (hmul : ((u.eval ρ).toNat : Reference.Scalar) *
      ((v.eval ρ).toNat : Reference.Scalar) = 1) :
    Modular.Lazy.AssertMulEqZModSpec P256.scalar ρ
      (Modular.Lazy.ofElem P256.scalar a)
      (Modular.Lazy.ofElem P256.scalar b)
      (Modular.Lazy.ofElem P256.scalar P256.fnOne) := by
  unfold Modular.Lazy.AssertMulEqZModSpec
  simp only [Modular.Lazy.evalZMod_ofElem]
  rw [elem_evalZMod_eq_cast ha, elem_evalZMod_eq_cast hb,
    elem_evalZMod_eq_cast fnOne_valid, fnOne_evalNat,
    elem_evalNat_eq_u_eval ha hau hu,
    elem_evalNat_eq_u_eval hb hbv hv]
  exact hmul

theorem jointFoldPoint_eq_verificationPoint
    {digest : U 256} {sig : Signature}
    {r s sInv z u1Relaxed u2Relaxed u1 u2 : P256.Fn}
    (hdigest : digest.Valid ρ)
    (hr : r.Valid ρ) (hsInv : sInv.Valid ρ)
    (hu1 : u1.Valid ρ) (hu2 : u2.Valid ρ)
    (hrNat : r.evalNat ρ = (sig.r.eval ρ).toNat)
    (hsNat : s.evalNat ρ = (sig.s.eval ρ).toNat)
    (hsMul : (s.evalNat ρ : ZMod P256.scalar.modulus) *
      (sInv.evalNat ρ : ZMod P256.scalar.modulus) = 1)
    (hz : Modular.Lazy.evalElemZMod P256.scalar z ρ =
      Int.castRingHom (ZMod P256.scalar.modulus) (digest.intVal.eval ρ.int))
    (hu1Relaxed : Modular.Lazy.evalElemZMod P256.scalar u1Relaxed ρ =
      Modular.Lazy.evalElemZMod P256.scalar z ρ *
        Modular.Lazy.evalElemZMod P256.scalar sInv ρ)
    (hu2Relaxed : Modular.Lazy.evalElemZMod P256.scalar u2Relaxed ρ =
      Modular.Lazy.evalElemZMod P256.scalar r ρ *
        Modular.Lazy.evalElemZMod P256.scalar sInv ρ)
    (hu1Canonical : Modular.Lazy.evalElemZMod P256.scalar u1 ρ =
      Modular.Lazy.evalElemZMod P256.scalar u1Relaxed ρ)
    (hu2Canonical : Modular.Lazy.evalElemZMod P256.scalar u2 ρ =
      Modular.Lazy.evalElemZMod P256.scalar u2Relaxed ρ)
    (publicKey : Reference.Point) :
    JointFoldPoint ρ u1 u2 publicKey [:32].toList =
      Reference.verificationPoint (digest.eval ρ).toNat
        (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey := by
  have hsFieldNe : (s.evalNat ρ : ZMod P256.scalar.modulus) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hsMul
    exact zero_ne_one hsMul
  have hsInvEq : (sInv.evalNat ρ : ZMod P256.scalar.modulus) =
      (s.evalNat ρ : ZMod P256.scalar.modulus)⁻¹ :=
    Reference.Aux.inverse_eq_of_mul_eq_one hsFieldNe hsMul
  have hdigestCast : Int.castRingHom (ZMod P256.scalar.modulus)
      (digest.intVal.eval ρ.int) =
      ((digest.eval ρ).toNat : ZMod P256.scalar.modulus) := by
    rw [U.intVal_eval_eq_eval_toNat digest hdigest]
    simp
  have hu1Field : (u1.evalNat ρ : ZMod P256.scalar.modulus) =
      ((digest.eval ρ).toNat : ZMod P256.scalar.modulus) *
        (s.evalNat ρ : ZMod P256.scalar.modulus)⁻¹ := by
    rw [← elem_evalZMod_eq_cast hu1, hu1Canonical, hu1Relaxed, hz,
      hdigestCast, elem_evalZMod_eq_cast hsInv, hsInvEq]
  have hu2Field : (u2.evalNat ρ : ZMod P256.scalar.modulus) =
      (r.evalNat ρ : ZMod P256.scalar.modulus) *
        (s.evalNat ρ : ZMod P256.scalar.modulus)⁻¹ := by
    rw [← elem_evalZMod_eq_cast hu2, hu2Canonical, hu2Relaxed,
      elem_evalZMod_eq_cast hr, elem_evalZMod_eq_cast hsInv, hsInvEq]
  have hu1Val : (((digest.eval ρ).toNat : ZMod P256.scalar.modulus) *
        (s.evalNat ρ : ZMod P256.scalar.modulus)⁻¹).val =
      (u1.val.eval ρ).toNat := by
    have hval := congrArg ZMod.val hu1Field
    rw [ZMod.val_cast_of_lt
      (Modular.Elem.evalNat_lt P256.scalar hu1)] at hval
    exact hval.symm.trans (elem_evalNat_eq_u_eval hu1 rfl hu1.1)
  have hu2Val : (((r.evalNat ρ : ZMod P256.scalar.modulus) *
        (s.evalNat ρ : ZMod P256.scalar.modulus)⁻¹)).val =
      (u2.val.eval ρ).toNat := by
    have hval := congrArg ZMod.val hu2Field
    rw [ZMod.val_cast_of_lt
      (Modular.Elem.evalNat_lt P256.scalar hu2)] at hval
    exact hval.symm.trans (elem_evalNat_eq_u_eval hu2 rfl hu2.1)
  rw [JointFoldPoint_full]
  simp only [Reference.verificationPoint, ← hrNat, ← hsNat]
  rw [← hu1Val, ← hu2Val]
  rfl

theorem verifyDigest_complete_aux {digest : U 256} {key : PublicKey}
    {sig : Signature} {aux : Aux} {publicKey : Reference.Point}
    (hdigest : digest.Valid ρ)
    (hkeyX : key.x.Valid ρ) (hkeyY : key.y.Valid ρ)
    (hr : sig.r.Valid ρ) (hs : sig.s.Valid ρ)
    (hrInv : aux.rInv.Valid ρ) (hsInv : aux.sInv.Valid ρ)
    (hkeyXlt : key.x.intVal.eval ρ.int < P256.base.modulus)
    (hkeyYlt : key.y.intVal.eval ρ.int < P256.base.modulus)
    (hrlt : sig.r.intVal.eval ρ.int < P256.scalar.modulus)
    (hslt : sig.s.intVal.eval ρ.int < P256.scalar.modulus)
    (hrInvlt : aux.rInv.intVal.eval ρ.int < P256.scalar.modulus)
    (hsInvlt : aux.sInv.intVal.eval ρ.int < P256.scalar.modulus)
    (hcoords : Reference.HasCoordinates publicKey
      (Int.castRingHom P256.Reference.Field (key.x.intVal.eval ρ.int))
      (Int.castRingHom P256.Reference.Field (key.y.intVal.eval ρ.int)))
    (horder : P256.scalarModulus • publicKey = 0)
    (hrInvMul : ((sig.r.eval ρ).toNat : Reference.Scalar) *
      ((aux.rInv.eval ρ).toNat : Reference.Scalar) = 1)
    (hsInvMul : ((sig.s.eval ρ).toNat : Reference.Scalar) *
      ((aux.sInv.eval ρ).toNat : Reference.Scalar) = 1)
    (hverifies : Reference.Verifies (digest.eval ρ).toNat
      (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey) :
    ⦃True⦄ Complete.interp ρ (verifyDigest digest key sig aux)
    ⦃fun _ => Reference.Verifies (digest.eval ρ).toNat
      (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey⦄ := by
  unfold verifyDigest canonicalizeInput canonicalizeKey canonicalizeSignature canonicalizeAux prepareVerification validateCanonicalInput deriveScalars deriveRelaxedScalars multiplyScalars canonicalizeScalars finishVerification computeVerificationSum checkVerificationX
  dsimp only
  vcgen
  vcgen_trivial
  case vc38 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' hsInv'
    apply onCurveZModSpec_of_hasCoordinates (publicKey := publicKey)
    have hxEval := congrArg (fun u : U 256 => u.intVal.eval ρ.int) hqx.2
    have hyEval := congrArg (fun u : U 256 => u.intVal.eval ρ.int) hqy.2
    rw [hxEval, hyEval]
    exact hcoords
  case vc26 | vc27 | vc31 | vc32 | vc16 | vc18 =>
    exact Modular.Lazy.ofElem_valid P256.scalar (by aesop)
  case vc28 | vc33 => exact Modular.Lazy.ofElem_valid P256.scalar fnOne_valid
  case vc34 =>
    exact assertMulEqSpec_of_u_mul (by aesop) (by aesop)
      (by aesop) (by aesop) hr hrInv hrInvMul
  case vc29 =>
    exact assertMulEqSpec_of_u_mul (by aesop) (by aesop)
      (by aesop) (by aesop) hs hsInv hsInvMul
  case vc17 | vc19 | vc30 | vc35 =>
    norm_num [Modular.Lazy.ofElem, Modular.Lazy.quotientExtraBits]
  case vc24 => exact U.intVal_nonneg digest hdigest
  case vc25 =>
    exact (U.intVal_lt_two_pow digest hdigest).trans (by
      norm_num [P256.scalar, P256.scalarModulus])
  case vc10 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 hu2
    exact hu1.1.1
  case vc11 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 hu2
    exact hu2.1.1
  case vc12 => exact ⟨(by aesop), (by aesop), baseOne_valid⟩
  case vc13 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 hu2
    apply ofElems_represents_of_hasCoordinates (publicKey := publicKey)
    have hxEval := congrArg (fun u : U 256 => u.intVal.eval ρ.int) hqx.2
    have hyEval := congrArg (fun u : U 256 => u.intVal.eval ρ.int) hqy.2
    rw [hxEval, hyEval]
    exact hcoords
  case vc8 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 u2 hu2 hsum
    exact hsum.1.2.1
  case vc9 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 u2 hu2 hsum
    rw [hsum.1.1]
    norm_num [Modular.Lazy.quotientExtraBits]
  case vc6 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 u2 hu2 sum hsum hxCanonical
    exact U.intVal_nonneg value.val hxCanonical.1.1
  case vc7 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 u2 hu2 sum hsum hxCanonical
    exact hxCanonical.1.2.trans (by
      norm_num [P256.base, P256.baseModulus, P256.scalar,
        P256.scalarModulus])
  case vc1 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 u2 hu2 hsum
    have hrNat : r.evalNat ρ = (sig.r.eval ρ).toNat :=
      elem_evalNat_eq_u_eval hr'.1 hr'.2 hr
    have hsNat : s.evalNat ρ = (sig.s.eval ρ).toNat :=
      elem_evalNat_eq_u_eval hs'.1 hs'.2 hs
    have hsInvNat : sInv.evalNat ρ = (aux.sInv.eval ρ).toNat :=
      elem_evalNat_eq_u_eval hsInv'.1 hsInv'.2 hsInv
    have hsMul' : (s.evalNat ρ : ZMod P256.scalar.modulus) *
        (sInv.evalNat ρ : ZMod P256.scalar.modulus) = 1 := by
      rw [hsNat, hsInvNat]
      change ((sig.s.eval ρ).toNat : ZMod P256.scalarModulus) *
        ((aux.sInv.eval ρ).toNat : ZMod P256.scalarModulus) = 1
      change ((sig.s.eval ρ).toNat : ZMod P256.scalarModulus) *
        ((aux.sInv.eval ρ).toNat : ZMod P256.scalarModulus) = 1 at hsInvMul
      exact hsInvMul
    have hsumPoint := jointFoldPoint_eq_verificationPoint hdigest hr'.1
      hsInv'.1 hu1.1 hu2.1 hrNat hsNat hsMul' hz.2 hu1Relaxed.2
      hu2Relaxed.2 hu1.2 hu2.2 publicKey
    rw [hsumPoint] at hsum
    have hverificationNonzero : Reference.verificationPoint
        (digest.eval ρ).toNat (sig.r.eval ρ).toNat
          (sig.s.eval ρ).toNat publicKey ≠ 0 := by
      rcases hverifies with ⟨_, _, _, _, _, hfinal⟩
      intro hzero
      rw [hzero] at hfinal
      exact hfinal
    have hsumInfinity : value.infinity.eval ρ.int = 0 := by
      rcases hpoint : Reference.verificationPoint (digest.eval ρ).toNat
          (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey with
        _ | ⟨pointX, pointY, hpointCurve⟩
      · exact (hverificationNonzero hpoint).elim
      · exact (P256.Reference.Aux.represents_some
          (hpoint ▸ hsum.2.1)).1
    simp [hsumInfinity]
  case vc3 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv' _ hcurve _ hrMul _ hsMul z hz
      u1Relaxed hu1Relaxed u2Relaxed hu2Relaxed u1 hu1 u2 hu2 sum hsum xCanonical hxCanonical
      hxModN
    have hrNat : r.evalNat ρ = (sig.r.eval ρ).toNat :=
      elem_evalNat_eq_u_eval hr'.1 hr'.2 hr
    have hsNat : s.evalNat ρ = (sig.s.eval ρ).toNat :=
      elem_evalNat_eq_u_eval hs'.1 hs'.2 hs
    have hsInvNat : sInv.evalNat ρ = (aux.sInv.eval ρ).toNat :=
      elem_evalNat_eq_u_eval hsInv'.1 hsInv'.2 hsInv
    have hsMul' : (s.evalNat ρ : ZMod P256.scalar.modulus) *
        (sInv.evalNat ρ : ZMod P256.scalar.modulus) = 1 := by
      rw [hsNat, hsInvNat]
      change ((sig.s.eval ρ).toNat : ZMod P256.scalarModulus) *
        ((aux.sInv.eval ρ).toNat : ZMod P256.scalarModulus) = 1
      change ((sig.s.eval ρ).toNat : ZMod P256.scalarModulus) *
        ((aux.sInv.eval ρ).toNat : ZMod P256.scalarModulus) = 1 at hsInvMul
      exact hsInvMul
    have hsumPoint := jointFoldPoint_eq_verificationPoint hdigest hr'.1
      hsInv'.1 hu1.1 hu2.1 hrNat hsNat hsMul' hz.2 hu1Relaxed.2
      hu2Relaxed.2 hu1.2 hu2.2 publicKey
    rw [hsumPoint] at hsum
    have hverificationNonzero : Reference.verificationPoint
        (digest.eval ρ).toNat (sig.r.eval ρ).toNat
          (sig.s.eval ρ).toNat publicKey ≠ 0 := by
      rcases hverifies with ⟨_, _, _, _, _, hfinal⟩
      intro hzero
      rw [hzero] at hfinal
      exact hfinal
    have hsumInfinity : sum.infinity.eval ρ.int = 0 := by
      rcases hpoint : Reference.verificationPoint (digest.eval ρ).toNat
          (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey with
        _ | ⟨pointX, pointY, hpointCurve⟩
      · exact (hverificationNonzero hpoint).elim
      · exact (P256.Reference.Aux.represents_some
          (hpoint ▸ hsum.2.1)).1
    obtain ⟨hxModValid, hxModSem⟩ := hxModN
    rcases hverifies with ⟨_, _, _, _, _, hfinal⟩
    rcases hpoint : Reference.verificationPoint (digest.eval ρ).toNat
        (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey with
      _ | ⟨pointX, pointY, hpointCurve⟩
    · exact (hverificationNonzero hpoint).elim
    · have hsumSome := P256.Reference.Aux.represents_some
        (hpoint ▸ hsum.2.1)
      have hxPoint : Modular.Lazy.evalElemZMod P256.base
          xCanonical ρ = pointX :=
        hxCanonical.2.trans hsumSome.2.1
      have hxCanonicalNat : xCanonical.evalNat ρ = pointX.val := by
        have hxPoint' : (xCanonical.evalNat ρ : P256.Reference.Field) =
            pointX := by
          unfold Modular.Lazy.evalElemZMod at hxPoint
          rw [← Modular.Elem.evalNat_cast P256.base
            hxCanonical.1] at hxPoint
          exact hxPoint
        have hval := congrArg ZMod.val hxPoint'
        rw [ZMod.val_cast_of_lt
          (Modular.Elem.evalNat_lt P256.base hxCanonical.1)] at hval
        exact hval
      have hvalueatCast : Modular.Lazy.evalElemZMod P256.scalar
          value ρ = (value.evalNat ρ : ZMod P256.scalar.modulus) := by
        unfold Modular.Lazy.evalElemZMod Modular.Elem.evalNat
        have hnonneg := U.intVal_nonneg value.val hxModValid.1
        rw [← Int.cast_natCast]
        exact congrArg (Int.castRingHom (ZMod P256.scalar.modulus))
          (Int.toNat_of_nonneg hnonneg).symm
      have hxCanonicalScalarCast :
          (Int.castRingHom (ZMod P256.scalar.modulus)
            (xCanonical.val.intVal.eval ρ.int)) =
            (xCanonical.evalNat ρ : ZMod P256.scalar.modulus) := by
        rw [← Modular.Elem.evalNat_cast P256.base hxCanonical.1]
        rfl
      have hxModField :
          (value.evalNat ρ : ZMod P256.scalar.modulus) =
            (xCanonical.evalNat ρ : ZMod P256.scalar.modulus) := by
        rw [← hvalueatCast, hxModSem, hxCanonicalScalarCast]
      have hxModVal := congrArg ZMod.val hxModField
      rw [ZMod.val_cast_of_lt
          (Modular.Elem.evalNat_lt P256.scalar hxModValid),
        ZMod.val_natCast, hxCanonicalNat] at hxModVal
      rw [hpoint] at hfinal
      rw [hrNat]
      exact hxModVal.trans (by
        simpa [P256.scalar_modulus_eq] using hfinal)

theorem verifyDigest_sound_aux {digest : U 256} {key : PublicKey}
    {sig : Signature} {aux : Aux}
    (hdigest : digest.Valid ρ)
    (hkeyX : key.x.Valid ρ) (hkeyY : key.y.Valid ρ)
    (hr : sig.r.Valid ρ) (hs : sig.s.Valid ρ)
    (hrInv : aux.rInv.Valid ρ) (hsInv : aux.sInv.Valid ρ) :
    ⦃True⦄ Sound.interp ρ (verifyDigest digest key sig aux)
    ⦃fun _ => ∃ publicKey : Reference.Point,
      Reference.HasCoordinates publicKey
        (Int.castRingHom P256.Reference.Field
          (key.x.intVal.eval ρ.int))
        (Int.castRingHom P256.Reference.Field
          (key.y.intVal.eval ρ.int)) ∧
      Reference.Verifies (digest.eval ρ).toNat
        (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey⦄ := by
  unfold verifyDigest canonicalizeInput canonicalizeKey canonicalizeSignature canonicalizeAux prepareVerification validateCanonicalInput deriveScalars deriveRelaxedScalars multiplyScalars canonicalizeScalars finishVerification computeVerificationSum checkVerificationX
  dsimp only
  vcgen
  vcgen_trivial
  case vc5 => exact P256.Reference.pointOfCircuit ρ _ _ (by assumption)
  case vc4 => exact P256.Reference.Aux.ofElems_represents_pointOfCircuit (by assumption)
  case vc2 | vc3 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv'
      _ hcurve _ hrMul _ hsMul z hz u1Relaxed hu1Relaxed
      u2Relaxed hu2Relaxed u1 hu1 hu2
    first
    | exact hu1.1.1
    | exact hu2.1.1
  case vc1 =>
    rename_i qx hqx qy hqy r hr' s hs' rInv hrInv' sInv hsInv'
      _ hcurve _ hrMul _ hsMul z hz u1Relaxed hu1Relaxed
      u2Relaxed hu2Relaxed u1 hu1 u2 hu2 sum hsum hfinite
      xCanonical hxCanonical hxModN _ hfinalEq
    let publicKey := P256.Reference.pointOfCircuit ρ qx qy hcurve
    have hrMul' : (r.evalNat ρ : ZMod P256.scalar.modulus) *
        (rInv.evalNat ρ : ZMod P256.scalar.modulus) = 1 := by
      unfold Modular.Lazy.AssertMulEqZModSpec at hrMul
      simp only [Modular.Lazy.evalZMod_ofElem] at hrMul
      rw [elem_evalZMod_eq_cast hr'.1, elem_evalZMod_eq_cast hrInv'.1,
        elem_evalZMod_eq_cast fnOne_valid, fnOne_evalNat] at hrMul
      simpa using hrMul
    have hsMul' : (s.evalNat ρ : ZMod P256.scalar.modulus) *
        (sInv.evalNat ρ : ZMod P256.scalar.modulus) = 1 := by
      unfold Modular.Lazy.AssertMulEqZModSpec at hsMul
      simp only [Modular.Lazy.evalZMod_ofElem] at hsMul
      rw [elem_evalZMod_eq_cast hs'.1, elem_evalZMod_eq_cast hsInv'.1,
        elem_evalZMod_eq_cast fnOne_valid, fnOne_evalNat] at hsMul
      simpa using hsMul
    have hrFieldNe : (r.evalNat ρ : ZMod P256.scalar.modulus) ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hrMul'
      exact zero_ne_one hrMul'
    have hsFieldNe : (s.evalNat ρ : ZMod P256.scalar.modulus) ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hsMul'
      exact zero_ne_one hsMul'
    have hrPos : 0 < r.evalNat ρ := Nat.pos_of_ne_zero fun hzero =>
      hrFieldNe (by simp [hzero])
    have hsPos : 0 < s.evalNat ρ := Nat.pos_of_ne_zero fun hzero =>
      hsFieldNe (by simp [hzero])
    have hrNat := elem_evalNat_eq_u_eval hr'.1 hr'.2 hr
    have hsNat := elem_evalNat_eq_u_eval hs'.1 hs'.2 hs
    have hsumPoint := jointFoldPoint_eq_verificationPoint hdigest hr'.1
      hsInv'.1 hu1.1 hu2.1 hrNat hsNat hsMul' hz.2 hu1Relaxed.2
      hu2Relaxed.2 hu1.2 hu2.2 publicKey
    rw [hsumPoint] at hsum
    have hsumInfinity : sum.infinity.eval ρ.int = 0 := by
      simpa using hfinite.symm
    have hverificationNonzero : Reference.verificationPoint
        (digest.eval ρ).toNat (sig.r.eval ρ).toNat
          (sig.s.eval ρ).toNat publicKey ≠ 0 := by
      intro hzero
      have hinfinity := P256.Reference.Aux.represents_zero (hzero ▸ hsum.1)
      omega
    rcases hpoint : Reference.verificationPoint (digest.eval ρ).toNat
        (sig.r.eval ρ).toNat (sig.s.eval ρ).toNat publicKey with
      _ | ⟨pointX, pointY, hpointCurve⟩
    · exact (hverificationNonzero hpoint).elim
    · have hsumSome := P256.Reference.Aux.represents_some (hpoint ▸ hsum.1)
      have hxPoint : Modular.Lazy.evalElemZMod P256.base xCanonical ρ =
          pointX := hxCanonical.2.trans hsumSome.2.1
      have hxCanonicalNat : xCanonical.evalNat ρ = pointX.val := by
        have hxPoint' : (xCanonical.evalNat ρ : P256.Reference.Field) =
            pointX := by
          unfold Modular.Lazy.evalElemZMod at hxPoint
          rw [← Modular.Elem.evalNat_cast P256.base hxCanonical.1] at hxPoint
          exact hxPoint
        have hval := congrArg ZMod.val hxPoint'
        rw [ZMod.val_cast_of_lt
          (Modular.Elem.evalNat_lt P256.base hxCanonical.1)] at hval
        exact hval
      have hxModNatCast : Modular.Lazy.evalElemZMod P256.scalar a ρ =
          (a.evalNat ρ : ZMod P256.scalar.modulus) := by
        unfold Modular.Lazy.evalElemZMod Modular.Elem.evalNat
        have hnonneg := U.intVal_nonneg a.val hxModN.1
        rw [← Int.cast_natCast]
        exact congrArg (Int.castRingHom (ZMod P256.scalar.modulus))
          (Int.toNat_of_nonneg hnonneg).symm
      have hxCanonicalScalarCast :
          (Int.castRingHom (ZMod P256.scalar.modulus)
            (xCanonical.val.intVal.eval ρ.int)) =
            (xCanonical.evalNat ρ : ZMod P256.scalar.modulus) := by
        rw [← Modular.Elem.evalNat_cast P256.base hxCanonical.1]
        rfl
      have hxModField : (a.evalNat ρ : ZMod P256.scalar.modulus) =
          (xCanonical.evalNat ρ : ZMod P256.scalar.modulus) := by
        rw [← hxModNatCast, hxModN.2, hxCanonicalScalarCast]
      rw [hfinalEq] at hxModField
      have hxModVal := congrArg ZMod.val hxModField
      rw [ZMod.val_cast_of_lt (Modular.Elem.evalNat_lt P256.scalar hr'.1),
        ZMod.val_natCast, hrNat, hxCanonicalNat] at hxModVal
      refine ⟨publicKey, ?_, ?_⟩
      · unfold publicKey Reference.HasCoordinates
        simp only [P256.Reference.pointOfCircuit,
          WeierstrassCurve.Affine.Point.mk]
        simp [P256.Reference.coordinates, hqx.2, hqy.2]
      · unfold Reference.Verifies
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold publicKey P256.Reference.pointOfCircuit
          exact WeierstrassCurve.Affine.Point.some_ne_zero _
        · simpa [hrNat] using hrPos
        · simpa [P256.scalar_modulus_eq, hrNat] using
            (Modular.Elem.evalNat_lt P256.scalar hr'.1)
        · simpa [hsNat] using hsPos
        · simpa [P256.scalar_modulus_eq, hsNat] using
            (Modular.Elem.evalNat_lt P256.scalar hs'.1)
        · rw [hpoint]
          simpa [P256.scalar_modulus_eq, hrNat] using hxModVal.symm

theorem verifyDigestInputWord_eval_inputs
    {ρ : WF.Valuation} (inputs : Vector Bool verifyDigestInputBits)
    (hbits : ∀ i : Fin verifyDigestInputBits, ρ.bool i.val = inputs[i])
    (slot : Fin 7) :
    Word.eval ρ.bool
      (verifyDigestInputWord (Vector.ofFn fun i => ({i.val} : LC Bool)) slot) =
      verifyDigestInputValue inputs slot := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [Word.eval, BitVec.getElem_ofFnLE, Fin.getElem_fin,
    verifyDigestInputWord, Vector.getElem_ofFn, LC.eval_singleton,
    verifyDigestInputValue]
  exact hbits ⟨slot.val * 256 + i, by
    simp [verifyDigestInputBits]
    omega⟩

theorem verifyDigestInputWords_eval_inputs
    {ρ : WF.Valuation} (inputs : Vector Bool verifyDigestInputBits)
    (hbits : ∀ i : Fin verifyDigestInputBits, ρ.bool i.val = inputs[i]) :
    (verifyDigestInputWords (Vector.ofFn fun i => ({i.val} : LC Bool))).map
        (Word.eval ρ.bool) =
      Vector.ofFn (verifyDigestInputValue inputs) := by
  apply Vector.ext
  intro i hi
  simpa [verifyDigestInputWords] using
    verifyDigestInputWord_eval_inputs inputs hbits ⟨i, hi⟩

theorem verifyDigestFromBits_sound_aux
    (inputs : Vector Bool verifyDigestInputBits) :
    ⦃∀ i : Fin verifyDigestInputBits, ρ.bool i.val = inputs[i]⦄
      Sound.interp ρ
        (verifyDigestFromBits (Vector.ofFn fun i => ({i.val} : LC Bool)))
    ⦃fun _ => ∃ publicKey : Reference.Point,
      Reference.HasCoordinates publicKey
        (verifyDigestInputValue inputs 1).toNat
        (verifyDigestInputValue inputs 2).toNat ∧
      Reference.Verifies (verifyDigestInputValue inputs 0).toNat
        (verifyDigestInputValue inputs 3).toNat
        (verifyDigestInputValue inputs 4).toNat publicKey⦄ := by
  unfold verifyDigestFromBits
  vcgen (errorOnMissingSpec := false) [-Sound.interp_mapM, U.mapM_fromWord_sound]
  case vc1 =>
    rename_i hbits hvalues
    have hvalue (slot : Nat) (hslot : slot < 7) :
        (a[slot]'hslot).eval ρ =
          verifyDigestInputValue inputs ⟨slot, hslot⟩ := by
      have hall := hvalues.eval_eq.trans
        (verifyDigestInputWords_eval_inputs inputs hbits)
      have h := congrArg
        (fun xs : Vector (BitVec 256) 7 => xs[slot]'hslot) hall
      simpa only [Vector.getElem_map, Vector.getElem_ofFn] using h
    have hqxInt : a[1].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 1).toNat : Int) :=
      (U.intVal_eval_eq_eval_toNat a[1] (hvalues 1).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 1 (by omega)))
    have hqyInt : a[2].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 2).toNat : Int) :=
      (U.intVal_eval_eq_eval_toNat a[2] (hvalues 2).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 2 (by omega)))
    have hqxField :
        (Int.castRingHom P256.Reference.Field) (a[1].intVal.eval ρ.int) =
          ((verifyDigestInputValue inputs 1).toNat : P256.Reference.Field) := by
      rw [hqxInt]
      simp
    have hqyField :
        (Int.castRingHom P256.Reference.Field) (a[2].intVal.eval ρ.int) =
          ((verifyDigestInputValue inputs 2).toNat : P256.Reference.Field) := by
      rw [hqyInt]
      simp
    have ht := verifyDigest_sound_aux
      (digest := a[0]) (key := ⟨a[1], a[2]⟩)
      (sig := ⟨a[3], a[4]⟩)
      (aux := ⟨a[5], a[6]⟩)
      (hvalues 0).1 (hvalues 1).1 (hvalues 2).1
      (hvalues 3).1 (hvalues 4).1 (hvalues 5).1 (hvalues 6).1
    have htSpec :
        ⦃True⦄ Sound.interp ρ
          (verifyDigest a[0] ⟨a[1], a[2]⟩
            ⟨a[3], a[4]⟩ ⟨a[5], a[6]⟩)
        ⦃fun _ => ∃ publicKey : Reference.Point,
          Reference.HasCoordinates publicKey
            (verifyDigestInputValue inputs 1).toNat
            (verifyDigestInputValue inputs 2).toNat ∧
          Reference.Verifies (verifyDigestInputValue inputs 0).toNat
            (verifyDigestInputValue inputs 3).toNat
            (verifyDigestInputValue inputs 4).toNat publicKey⦄ := by
      refine Triple.intro (Triple.entails_wp_of_pre_post ht (fun _ => trivial) ?_)
      intro _ hex
      rcases hex with ⟨publicKey, hcoords, hverifies⟩
      refine ⟨publicKey, ?_, ?_⟩
      · rw [hqxField, hqyField] at hcoords
        exact hcoords
      · convert hverifies using 1
        · exact (congrArg BitVec.toNat (hvalue 0 (by omega))).symm
        · exact (congrArg BitVec.toNat (hvalue 3 (by omega))).symm
        · exact (congrArg BitVec.toNat (hvalue 4 (by omega))).symm
    exact htSpec.le_wp trivial

theorem verifyDigestFromBits_complete_aux
    (inputs : Vector Bool verifyDigestInputBits)
    (publicKey : Reference.Point)
    (hbits : ∀ i : Fin verifyDigestInputBits, ρ.bool i.val = inputs[i])
    (hkeyXlt : (verifyDigestInputValue inputs 1).toNat < P256.base.modulus)
    (hkeyYlt : (verifyDigestInputValue inputs 2).toNat < P256.base.modulus)
    (hrInvlt : (verifyDigestInputValue inputs 5).toNat < P256.scalar.modulus)
    (hsInvlt : (verifyDigestInputValue inputs 6).toNat < P256.scalar.modulus)
    (hcoords : Reference.HasCoordinates publicKey
      (verifyDigestInputValue inputs 1).toNat
      (verifyDigestInputValue inputs 2).toNat)
    (horder : P256.scalarModulus • publicKey = 0)
    (hrInvMul :
      ((verifyDigestInputValue inputs 3).toNat : Reference.Scalar) *
        ((verifyDigestInputValue inputs 5).toNat : Reference.Scalar) = 1)
    (hsInvMul :
      ((verifyDigestInputValue inputs 4).toNat : Reference.Scalar) *
        ((verifyDigestInputValue inputs 6).toNat : Reference.Scalar) = 1)
    (hverifies : Reference.Verifies
      (verifyDigestInputValue inputs 0).toNat
      (verifyDigestInputValue inputs 3).toNat
      (verifyDigestInputValue inputs 4).toNat publicKey) :
    ⦃True⦄ Complete.interp ρ
      (verifyDigestFromBits (Vector.ofFn fun i => ({i.val} : LC Bool)))
    ⦃fun _ => True⦄ := by
  unfold verifyDigestFromBits
  vcgen (errorOnMissingSpec := false) [-Complete.interp_mapM, U.mapM_fromWord_complete]
  case vc1 =>
    rename_i hvalues
    have hvalue (slot : Nat) (hslot : slot < 7) :
        (value[slot]'hslot).eval ρ =
          verifyDigestInputValue inputs ⟨slot, hslot⟩ := by
      have hall := hvalues.eval_eq.trans
        (verifyDigestInputWords_eval_inputs inputs hbits)
      have h := congrArg
        (fun xs : Vector (BitVec 256) 7 => xs[slot]'hslot) hall
      simpa only [Vector.getElem_map, Vector.getElem_ofFn] using h
    have hqxInt : value[1].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 1).toNat : Int) := by
      exact (U.intVal_eval_eq_eval_toNat value[1] (hvalues 1).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 1 (by omega)))
    have hqyInt : value[2].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 2).toNat : Int) := by
      exact (U.intVal_eval_eq_eval_toNat value[2] (hvalues 2).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 2 (by omega)))
    have hrInt : value[3].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 3).toNat : Int) := by
      exact (U.intVal_eval_eq_eval_toNat value[3] (hvalues 3).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 3 (by omega)))
    have hsInt : value[4].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 4).toNat : Int) := by
      exact (U.intVal_eval_eq_eval_toNat value[4] (hvalues 4).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 4 (by omega)))
    have hrInvInt : value[5].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 5).toNat : Int) := by
      exact (U.intVal_eval_eq_eval_toNat value[5] (hvalues 5).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 5 (by omega)))
    have hsInvInt : value[6].intVal.eval ρ.int =
        ((verifyDigestInputValue inputs 6).toNat : Int) := by
      exact (U.intVal_eval_eq_eval_toNat value[6] (hvalues 6).1).trans
        (congrArg (fun x : BitVec 256 => (x.toNat : Int))
          (hvalue 6 (by omega)))
    have hdigestNat := congrArg BitVec.toNat (hvalue 0 (by omega))
    have hrNat := congrArg BitVec.toNat (hvalue 3 (by omega))
    have hsNat := congrArg BitVec.toNat (hvalue 4 (by omega))
    have hrInvNat := congrArg BitVec.toNat (hvalue 5 (by omega))
    have hsInvNat := congrArg BitVec.toNat (hvalue 6 (by omega))
    have ht := verifyDigest_complete_aux
      (digest := value[0]) (key := ⟨value[1], value[2]⟩)
      (sig := ⟨value[3], value[4]⟩)
      (aux := ⟨value[5], value[6]⟩) (publicKey := publicKey)
      (hvalues 0).1 (hvalues 1).1 (hvalues 2).1 (hvalues 3).1
      (hvalues 4).1 (hvalues 5).1 (hvalues 6).1
      (by rw [hqxInt]; exact_mod_cast hkeyXlt)
      (by rw [hqyInt]; exact_mod_cast hkeyYlt)
      (by rw [hrInt]; exact_mod_cast hverifies.2.2.1)
      (by rw [hsInt]; exact_mod_cast hverifies.2.2.2.2.1)
      (by rw [hrInvInt]; exact_mod_cast hrInvlt)
      (by rw [hsInvInt]; exact_mod_cast hsInvlt)
      (by rw [hqxInt, hqyInt]; simpa using hcoords)
      horder
      (by
        change ((value[3].eval ρ).toNat : Reference.Scalar) *
          ((value[5].eval ρ).toNat : Reference.Scalar) = 1
        calc
          _ = ((verifyDigestInputValue inputs 3).toNat : Reference.Scalar) *
              ((verifyDigestInputValue inputs 5).toNat : Reference.Scalar) :=
            congrArg₂ (fun x y : Reference.Scalar => x * y)
              (congrArg (fun n : Nat => (n : Reference.Scalar)) hrNat)
              (congrArg (fun n : Nat => (n : Reference.Scalar)) hrInvNat)
          _ = 1 := hrInvMul)
      (by
        change ((value[4].eval ρ).toNat : Reference.Scalar) *
          ((value[6].eval ρ).toNat : Reference.Scalar) = 1
        calc
          _ = ((verifyDigestInputValue inputs 4).toNat : Reference.Scalar) *
              ((verifyDigestInputValue inputs 6).toNat : Reference.Scalar) :=
            congrArg₂ (fun x y : Reference.Scalar => x * y)
              (congrArg (fun n : Nat => (n : Reference.Scalar)) hsNat)
              (congrArg (fun n : Nat => (n : Reference.Scalar)) hsInvNat)
          _ = 1 := hsInvMul)
      (by
        change Reference.Verifies (value[0].eval ρ).toNat
          (value[3].eval ρ).toNat (value[4].eval ρ).toNat publicKey
        convert hverifies using 1
        · exact hdigestNat
        · exact hrNat
        · exact hsNat)
    have htTrue :
        ⦃True⦄ Complete.interp ρ
          (verifyDigest value[0] ⟨value[1], value[2]⟩
            ⟨value[3], value[4]⟩ ⟨value[5], value[6]⟩)
        ⦃fun _ => True⦄ := by
      exact Triple.intro (Triple.entails_wp_of_pre_post ht (fun _ => trivial)
        (fun _ _ => True.intro))
    exact htTrue.le_wp trivial

end Freiwire.F2Z.Examples.EcdsaP256
