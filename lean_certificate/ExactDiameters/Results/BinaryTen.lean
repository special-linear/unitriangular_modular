module

public import ExactDiameters.Binary.WindowCover
public import ExactDiameters.WindowCheck
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
public import ExactDiameters.ProductChecks
public import ExactDiameters.Lower

/-! # Exact diameter in size ten over the binary field -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

theorem cover_10_mod_2 : Covers 9 2 54 (representativeKeys 10 2) := by
  have hk : representativeKeys 10 2 = [6683514372184] := by native_decide
  rw [hk]
  exact DoubleSweep.covers DoubleSweep.checked_labels DoubleSweep.checked

theorem upper_10_mod_2 : diameter 9 2 ≤ 53 :=
  diameter_le_of_cover cover_10_mod_2 products_10_mod_2

theorem diameter_10_mod_2 : diameter 9 2 = 53 :=
  le_antisymm upper_10_mod_2 lower_10_mod_2

end UnitriangularModularDiameter.Exact
