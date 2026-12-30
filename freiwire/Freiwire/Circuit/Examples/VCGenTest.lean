module

import Freiwire.Circuit.VCGen

namespace Freiwire.Circuit.Examples.VCGenTest

open Concrete Std.WP
set_option experimental.vcgen true
set_option linter.concreteInstances false

/-- Compute x^(n+1). The backend flag selects direct multiplication or
a hinted product whose value must be checked on every iteration. -/
def power [Context] [Prime] (x : NF) (n : BitVec 32) : Circuit NF := do
  let direct ← hasBitCommitments
  let mut acc := x
  for _ in (0 : BitVec 32)...<n do
    if direct then
      acc := acc * x
    else
      let y ← hint do
        let a ← readF acc
        let b ← readF x
        pure (a * b)
      let _ ← assertEqF y (acc * x)
      acc := y
  pure acc

-- After k iterations the accumulator contains the initial x and k more factors.
private def expected [cfg : Config] (x : NF) (k : Nat) : NF :=
  let base : ZMod cfg.P := x
  base ^ (k + 1)

variable [cfg : Config] [Prime]

open scoped Sound.VCGen in
theorem power_sound (x : NF) (n : BitVec 32) :
    ⦃ True ⦄ power x n ⦃ fun y => y = expected x n.toNat ⦄ := by
  vcgen [power] invariants
  · fun pref _ acc => acc = expected x pref.length
  all_goals simp +zetaDelta [Std.Internal.ForIn.toList_rco, Std.Rco.size, expected, pow_succ] at *
  all_goals first | rfl | assumption

open scoped Complete.VCGen in
theorem power_complete (x : NF) (n : BitVec 32) :
    ⦃ True ⦄ power x n ⦃ fun y => y = expected x n.toNat ⦄ := by
  vcgen [power] invariants
  · fun pref _ acc => acc = expected x pref.length
  all_goals simp +zetaDelta [Std.Internal.ForIn.toList_rco, Std.Rco.size, expected, pow_succ] at *
  all_goals rfl

end Freiwire.Circuit.Examples.VCGenTest
