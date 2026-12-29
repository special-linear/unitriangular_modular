module

public import ExactDiameters.Lifts.QuarticLift
public import ExactDiameters.QuarticBallCheck
public import ExactDiameters.Lower

/-! # Exact diameter in size seven modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

theorem upper_7_mod_4 : diameter 6 4 ≤ 30 :=
  QuarticBall.upper_of_check QuarticBall.checked

theorem cover_7_mod_4 : Covers 6 4 31 [] := by
  intro g hg
  exact (not_lt_of_ge (diameter_le_iff.mp upper_7_mod_4 g) (Nat.lt_of_succ_le hg.1)).elim

theorem diameter_7_mod_4 : diameter 6 4 = 30 :=
  le_antisymm upper_7_mod_4 lower_7_mod_4

end UnitriangularModularDiameter.Exact
