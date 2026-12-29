module

public import FixedModulusAsymptotics.Upper.Seven.SevenMove
public import FixedModulusAsymptotics.Upper.Sweeps.Rates
public import Mathlib.Algebra.Field.ZMod
import FixedModulusAsymptotics.Upper.Schedules.PathBound
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Sweep

open Binary Finset


namespace Field7
open Track


def rate : Rate 7 := ⟨504,1007,72,overhead,by decide,
  fun t _ _ => 72*t,fun _ _ _ h => Nat.mul_le_mul_left _ h⟩

theorem upper : upperCoefficient 7 ≤ 1007/1008 := by
  have hv : rate.Valid := by
    intro d g r j s k hj hg ht hs hsub hk
    exact move g r j s k hj hg ht hs hsub hk
  refine (rate.upper hv).trans_eq ?_
  change (1007 : ℝ) / (2 * (504 : ℕ)) = _
  norm_num

end Field7

end Sweep

end UnitriangularModularDiameter.FixedModulus
