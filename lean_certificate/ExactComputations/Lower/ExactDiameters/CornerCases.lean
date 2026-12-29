module

public import CornerSearch
meta import CornerSearch

/-! # Missing corner entries near the first-superdiagonal bound -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Corner

theorem check11 : check (m := 10) 5 3 5 4 = true := by native_decide
theorem check12 : check (m := 11) 6 1 6 2 = true := by native_decide

end UnitriangularModularDiameter.Exact.Corner
