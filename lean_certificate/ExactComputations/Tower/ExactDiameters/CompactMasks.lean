module

public import BinaryBatches
meta import BinaryBatches

/-! # Verifying the compressed boundary tables -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Fast

/-- Every compressed entry decodes to the original mask. -/
theorem valid_tables : exactMasks 15 = true := by native_decide

end Fast

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
