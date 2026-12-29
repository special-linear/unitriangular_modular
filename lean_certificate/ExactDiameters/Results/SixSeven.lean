module

public import ExactDiameters.Lifts.SevenLift
public import ExactDiameters.Lower

/-! # Exact diameter in size six over the field of seven elements -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

theorem upper_6_mod_7 : diameter 5 7 ≤ 25 := SevenBall.upper

theorem cover_6_mod_7 : Covers 5 7 26 (representativeKeys 6 7) := by
  intro g hg
  exact (not_lt_of_ge (diameter_le_iff.mp upper_6_mod_7 g) (Nat.lt_of_succ_le hg.1)).elim

theorem diameter_6_mod_7 : diameter 5 7 = 25 :=
  le_antisymm upper_6_mod_7 lower_6_mod_7

end UnitriangularModularDiameter.Exact
