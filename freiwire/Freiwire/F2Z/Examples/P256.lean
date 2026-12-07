import Freiwire.F2Z.Examples.P256.Lemmas
import Freiwire.F2Z.Examples.P256.WF

open Freigen

/-!
# Correctness boundary for the P-256 circuit gadgets

Representations and circuits are defined in `P256.Impl`; supporting facts are
isolated in `P256.Lemmas`; Mathlib's affine point group is the only curve
semantics, defined in `P256.Reference`.
-/

namespace Freiwire.F2Z.Examples.P256

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

open Std.WP Lean.Order Std.Internal.Order
set_option experimental.vcgen true
open Modular

namespace Projective.Lazy

@[spec] theorem mul_sound_zmod {x y : Rep} :
    ⦃True⦄ Sound.interp ρ (mul x y)
    ⦃fun out => Modular.Lazy.MulZModSpec base ρ x y out⦄ :=
  Modular.Lazy.mul_sound_zmod base

@[spec] theorem mul_complete_zmod {x y : Rep}
    (hx : x.Valid ρ) (hy : y.Valid ρ)
    (hbound : x.bound * y.bound < 2 ^ Modular.Lazy.quotientExtraBits) :
    ⦃True⦄ Complete.interp ρ (mul x y)
    ⦃fun out => Modular.Lazy.MulZModSpec base ρ x y out ∧
      out.Valid ρ ∧ out.bound = 2⦄ :=
  Modular.Lazy.mul_complete_zmod base hx hy hbound

@[spec] theorem assertOnCurve_sound {x y : Fp} :
    ⦃True⦄ Sound.interp ρ (assertOnCurve x y)
    ⦃fun _ => OnCurveZModSpec ρ x y⦄ := by
  unfold assertOnCurve
  dsimp only
  vcgen
  rename_i x2 hx2 hx3 _ hcurve
  simp_all [Modular.Lazy.MulZModSpec,
    Modular.Lazy.AssertMulEqZModSpec, Modular.Lazy.evalZMod,
    Modular.Lazy.evalElemZMod, Modular.Lazy.ofElem, Modular.Lazy.add,
    Modular.Lazy.sub, Modular.Lazy.scale, base, Aux.curveB_intVal_eval]
  unfold OnCurveZModSpec
  dsimp
  linear_combination hcurve

@[spec] theorem assertOnCurve_complete {x y : Fp}
    (hx : x.Valid ρ) (hy : y.Valid ρ)
    (hcurve : OnCurveZModSpec ρ x y) :
    ⦃True⦄ Complete.interp ρ (assertOnCurve x y)
    ⦃fun _ => OnCurveZModSpec ρ x y⦄ := by
  unfold assertOnCurve
  dsimp only
  vcgen
  vcgen_trivial
  case vc2 | vc3 => exact Modular.Lazy.ofElem_valid base hy
  case vc4 =>
    rename_i hx3
    apply Modular.Lazy.sub_valid base
    · exact Modular.Lazy.add_valid base hx3.2.1
        (Modular.Lazy.ofElem_valid base
          (Modular.ofNat_valid base _ (by native_decide) (by native_decide)))
    · exact Modular.Lazy.scale_valid base
        (Modular.Lazy.ofElem_valid base hx) (by omega)
  case vc5 =>
    rename_i x2 hx2 hx3
    unfold Modular.Lazy.AssertMulEqZModSpec
    simp only [Modular.Lazy.evalZMod_sub, Modular.Lazy.evalZMod_add,
      Modular.Lazy.evalZMod_scale, Modular.Lazy.evalZMod_ofElem]
    unfold OnCurveZModSpec at hcurve
    dsimp at hcurve
    rw [hx3.1, hx2.1]
    have hb := Aux.curveB_intVal_eval (ρ := ρ)
    unfold Modular.Lazy.evalElemZMod at hb ⊢
    rw [hb]
    simp only [Modular.Lazy.evalZMod_ofElem]
    rw [pow_two, pow_succ] at hcurve
    unfold Modular.Lazy.evalElemZMod
    norm_num
    linear_combination hcurve
  case vc6 =>
    simp_all [Modular.Lazy.ofElem, Modular.Lazy.add,
      Modular.Lazy.sub, Modular.Lazy.scale,
      Modular.Lazy.quotientExtraBits]
  case vc8 | vc10 | vc11 => exact Modular.Lazy.ofElem_valid base hx
  case vc9 =>
    simp_all [Modular.Lazy.ofElem, Modular.Lazy.quotientExtraBits]
  case vc12 =>
    norm_num [Modular.Lazy.ofElem, Modular.Lazy.quotientExtraBits]


end Projective.Lazy

namespace Reference

@[simp] theorem negY_eq (x y : Field) :
    curve.toAffine.negY x y = -y := by
  simp [curve]

@[simp] theorem curve_a1 : curve.toAffine.a₁ = 0 := rfl

@[simp] theorem curve_a3 : curve.toAffine.a₃ = 0 := rfl

/-- A successful fused circuit check is exactly Mathlib's affine P-256
equation, not a separate hand-written curve predicate. -/
@[spec] theorem assertOnCurve_sound {x y : Fp} :
    ⦃True⦄ Sound.interp ρ (Projective.Lazy.assertOnCurve x y)
    ⦃fun _ => curve.toAffine.Equation
      (Int.castRingHom Field (x.val.intVal.eval ρ.int))
      (Int.castRingHom Field (y.val.intVal.eval ρ.int))⦄ := by
  exact Triple.intro (Triple.entails_wp_of_pre_post
    Projective.Lazy.assertOnCurve_sound (fun _ => trivial)
    (fun _ h => (equation_iff_short _ _).2 h))


/-- The complete affine slope algorithm used by the optimized P-256 circuit
has exactly Mathlib's affine elliptic-curve group law as its pure semantics.

This covers both identity cases, opposite points, ordinary chord addition,
and tangent addition.  The only trusted premise in the reference layer is
`baseModulus_prime`; nonsingularity and all group-law facts come from Mathlib.
-/
theorem slopeAddCoordinates_eq_mathlib (P Q : Point) :
    slopeAddCoordinates P Q = coordinates (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = curve.toAffine.negY x₂ y₂
    · simp only [slopeAddCoordinates, ite_eq_left hx, ite_eq_left hy]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
      rfl
    · simp only [slopeAddCoordinates, ite_eq_left hx, ite_eq_right hy]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy]
      simp only [coordinates]
      rw [Aux.resultX_eq_mathlib, Aux.resultY_eq_mathlib,
        Aux.tangentSlope_eq_mathlib hx hy]
  · simp only [slopeAddCoordinates, ite_eq_right hx]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    simp only [coordinates]
    rw [Aux.resultX_eq_mathlib, Aux.resultY_eq_mathlib,
      Aux.chordSlope_eq_mathlib hx]

end Reference

namespace AffineSlope

/-- Soundness of the selector-free doubling circuit.  `NormalizedRep` records
the `(0,0)` carrier used for infinity by the scalar-multiplication loop. -/
@[spec] theorem doubleComplete_sound_mathlib {P : Point}
    {p : Reference.Point}
    (hP : Reference.NormalizedRep ρ P p) :
    ⦃True⦄ Sound.interp ρ (doubleComplete P)
    ⦃fun out => Reference.NormalizedRep ρ out (p + p)⦄ := by
  unfold doubleComplete
  vcgen
  rename_i hslope out hout
  exact Aux.double_specs_mathlib hP hslope hout


/-- Witness generation for the real doubling circuit is total on a valid,
normalized Mathlib point representation.  This is circuit completeness: the
postcondition is reached through `Complete.interp`, not through a second
reference predicate. -/
@[spec] theorem doubleComplete_complete_mathlib {P : Point}
    {p : Reference.Point}
    (hvalid : P.Valid ρ)
    (hP : Reference.NormalizedRep ρ P p)
    (hdouble : p = 0 ∨ p + p ≠ 0) :
    ⦃True⦄ Complete.interp ρ (doubleComplete P)
    ⦃fun out => out.Valid ρ ∧
      Reference.NormalizedRep ρ out (p + p)⦄ := by
  unfold doubleComplete
  vcgen
  vcgen_trivial
  rename_i hslope out hout
  exact Aux.double_specs_mathlib hP hslope.2.2 hout.2


/-- Quotient well-formedness of the real doubling circuit under every pair
of total valuations. -/
theorem doubleComplete_wf :
    WF.GadgetSpec Point.WFRel doubleComplete Point.WFRel :=
  doubleComplete_wf_aux


/-- Soundness of the real complete-addition circuit against Mathlib's P-256
affine point group. -/
theorem addComplete_sound_mathlib {P Q : Point}
    {p q : Reference.Point}
    (hP : Reference.Represents ρ P p)
    (hQ : Reference.Represents ρ Q q) :
    ⦃True⦄ Sound.interp ρ (addComplete P Q)
    ⦃fun out => Reference.Represents ρ out (p + q)⦄ := by
  unfold addComplete
  vcgen
  rename_i hcontrol _ _ hcandidate out hout
  have hraw := Aux.add_specs_raw hP hQ hcontrol hcandidate hout
  unfold Reference.Represents
  exact ⟨hraw.1, hraw.2.trans (Reference.slopeAddCoordinates_eq_mathlib p q)⟩


/-- Complete addition also preserves the canonical `(0,0)` carrier for the
identity, which is the invariant consumed by selector-free doubling. -/
@[spec] theorem addComplete_sound_normalized {P Q : Point}
    {p q : Reference.Point}
    (hP : Reference.NormalizedRep ρ P p)
    (hQ : Reference.NormalizedRep ρ Q q) :
    ⦃True⦄ Sound.interp ρ (addComplete P Q)
    ⦃fun out => Reference.NormalizedRep ρ out (p + q)⦄ := by
  unfold addComplete
  vcgen
  rename_i hcontrol _ _ hcandidate out hout
  exact Aux.add_specs_normalized hP hQ hcontrol hcandidate hout
    (Reference.slopeAddCoordinates_eq_mathlib p q)


/-- Witness generation for the real complete-addition circuit is total on
valid normalized representatives.  The no-two-torsion premise is exactly the
condition needed by the tangent-slope branch. -/
@[spec] theorem addComplete_complete_mathlib {P Q : Point}
    {q p : Reference.Point}
    (hPvalid : P.Valid ρ) (hQvalid : Q.Valid ρ)
    (hP : Reference.NormalizedRep ρ P p)
    (hQ : Reference.NormalizedRep ρ Q q)
    (hnoTwoTorsion : p = 0 ∨ p + p ≠ 0) :
    ⦃True⦄ Complete.interp ρ (addComplete P Q)
    ⦃fun out => out.Valid ρ ∧
      Reference.NormalizedRep ρ out (p + q)⦄ := by
  unfold addComplete
  vcgen
  vcgen_trivial
  case vc2 =>
    rename_i hcontrol _ _ hcandidate out hout
    exact Aux.add_specs_normalized hP hQ hcontrol hcandidate.2.2.2.2.2.2
      hout.2 (Reference.slopeAddCoordinates_eq_mathlib p q)
  case vc8 =>
    rename_i _ _ _ hcandidate
    exact hcandidate.2.2.2.1
  case vc9 =>
    rename_i _ _ _ hcandidate
    exact hcandidate.2.2.2.2.2.1
  case vc12 => exact hP.1


/-- Quotient well-formedness of the real complete-addition circuit under
every pair of total valuations. -/
theorem addComplete_wf :
    WF.GadgetSpec
      (fun lv rv (left right : Point × Point) =>
        left.1.WFRel lv rv right.1 ∧ left.2.WFRel lv rv right.2)
      (fun input => addComplete input.1 input.2) Point.WFRel :=
  addComplete_wf_aux


end AffineSlope

end Freiwire.F2Z.Examples.P256
