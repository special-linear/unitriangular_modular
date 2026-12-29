module

public import ExactDiameters.Lifts.ModEightLift
public import ExactDiameters.ModEightBallCheck
public import ExactDiameters.ProductChecks
meta import ExactDiameters.Representatives
meta import ExactDiameters.ModEightBallCheck
public import ExactDiameters.Lower

/-! # Exact diameter in size six modulo eight -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

theorem upper_6_mod_8 : diameter 5 8 ≤ 28 := by
  apply ModEightBall.upper_of_check _ ModEightBall.checked
  rw [show ModEightBall.keys = representativeKeys 6 8 by native_decide]
  exact products_6_mod_8

theorem cover_6_mod_8 : Covers 5 8 29 (representativeKeys 6 8) := by
  intro g hg
  exact (not_lt_of_ge (diameter_le_iff.mp upper_6_mod_8 g) (Nat.lt_of_succ_le hg.1)).elim

theorem diameter_6_mod_8 : diameter 5 8 = 28 :=
  le_antisymm upper_6_mod_8 lower_6_mod_8

end UnitriangularModularDiameter.Exact
