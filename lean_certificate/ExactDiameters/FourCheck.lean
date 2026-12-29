module

public import FourColumns
meta import FourColumns

/-! # The three-column exclusion in size seven modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FourColumns

theorem checked : certificate 24 = true := by native_decide

end UnitriangularModularDiameter.Exact.FourColumns
