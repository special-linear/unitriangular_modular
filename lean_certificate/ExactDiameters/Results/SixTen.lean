module

public import ExactDiameters.Six.Scans.DirectCover
public import ExactDiameters.TenLabels
public import ExactDiameters.TenBands
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
public import ExactDiameters.Common.EndEntries
meta import ExactDiameters.Common.EndEntries
public import ExactDiameters.Lower

/-! # Exact diameter in size six modulo ten -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open FoldedSix

/-- All matrices with even length at least 32 lie in eight orbits. -/
theorem cover_6_mod_10 : Covers 5 10 32 (representativeKeys 6 10) := by
  have hk : representativeKeys 6 10 =
      [50050000000,50050400000,50055000000,50055400000,500005000000,500055000000,500055400000,550005000000] := by native_decide
  rw [hk]
  apply Direct.cover_of_check labels10 (by decide) (by decide) Direct.tenBands
  intro t hl hu
  simp only [List.mem_cons, List.not_mem_nil]
  omega

theorem upper_6_mod_10 : diameter 5 10 ≤ 32 :=
  diameter_le_of_zero_pair (by decide) 0 cover_6_mod_10 (by native_decide)

theorem diameter_6_mod_10 : diameter 5 10 = 32 :=
  le_antisymm upper_6_mod_10 lower_6_mod_10

end UnitriangularModularDiameter.Exact
