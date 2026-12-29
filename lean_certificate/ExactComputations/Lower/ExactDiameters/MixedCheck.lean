module

public import MixedColumns
meta import MixedColumns

/-! # Exhaustion of the mixed-modulus column search -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.MixedColumns

theorem checked : certificate 32 34 = true := by native_decide

end UnitriangularModularDiameter.Exact.MixedColumns
