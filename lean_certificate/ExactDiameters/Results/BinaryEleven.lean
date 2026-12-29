module

public import ExactDiameters.Binary.Tower.DuoAssembly
public import ExactDiameters.Binary.Intervals.TowerTwelve
public import ExactDiameters.Binary.Intervals.TowerThirteen
public import ExactDiameters.Binary.Intervals.TowerFourteen
public import ExactDiameters.Binary.Intervals.TowerFinal
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
meta import BinaryLadder
public import ExactDiameters.ProductChecks
public import ExactDiameters.Lower

/-! # Exact diameter in size eleven over the binary field -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open DoubleSweep.Tower

theorem cover_11_mod_2 : Covers 10 2 65 (representativeKeys 11 2) := by
  have h : representativeKeys 11 2 = keys11 := by native_decide
  rw [h]
  exact full_cover DoubleSweep.checked_labels checkedTwelve checkedThirteen checkedFourteen checkedFinal

theorem upper_11_mod_2 : diameter 10 2 ≤ 64 :=
  diameter_le_of_cover cover_11_mod_2 products_11_mod_2

theorem diameter_11_mod_2 : diameter 10 2 = 64 :=
  le_antisymm upper_11_mod_2 lower_11_mod_2

end UnitriangularModularDiameter.Exact
