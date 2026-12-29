module

public import ExactDiameters.Exclusions.BinaryLower
public import ExactDiameters.Binary.BinaryCover
public import ExactDiameters.BinaryCoverCheck

/-! # The binary unitriangular group in size nine has diameter 43 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

theorem cover_9_mod_2 : Covers 8 2 44 [] := BinaryBall.covers BinaryBall.checked

theorem upper_9_mod_2 : diameter 8 2 ≤ 43 :=
  diameter_le_of_empty_cover cover_9_mod_2

theorem diameter_9_mod_2 : diameter 8 2 = 43 :=
  le_antisymm upper_9_mod_2 lower_9_mod_2

end UnitriangularModularDiameter.Exact
