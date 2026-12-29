module

public import ParityColumns
meta import ParityColumns

/-! # Exhaustion of the two-column search with adjacent parities -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ParityColumns

theorem checked : certificate 30 32 = true := by native_decide

end UnitriangularModularDiameter.Exact.ParityColumns
