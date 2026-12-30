module

public import Freiwire.Circuit.Examples.Div
import all Freiwire.Circuit.Examples.Div
public import Freiwire.Circuit.Semantics
public import Mathlib.Algebra.Field.ZMod

public section

set_option linter.concreteInstances false

open Freigen

namespace Freiwire.Circuit.Examples.Div

open Concrete

variable [cfg : Config] [Prime]

theorem div_sound (x y : ZMod cfg.P) :
    Sound.wp (srcDiv (x, y)) fun q => q * y = x := by
  simp only [srcDiv, Sound.wp_bind, Sound.wp_hint, Sound.wp_assertEqF, Sound.wp_pure]
  exact fun _ h => h

theorem div_complete (x y : ZMod cfg.P) (hy : IsUnit y) :
    Complete.run (srcDiv (x, y)) = some (x * y⁻¹) := by
  simp [srcDiv]
  have h : x * y⁻¹ * y = x := by rw [mul_assoc, ZMod.inv_mul_of_unit _ hy, mul_one]
  exact ⟨h, rfl⟩

theorem bool_sound (x : ZMod cfg.P) :
    Sound.wp (srcBool x) fun b => b.val = b.val * b.val :=
  Sound.certW (srcBool x)

end Freiwire.Circuit.Examples.Div
