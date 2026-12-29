module

public import BinaryGates
meta import BinaryGates

/-! # Exhaustion at binary length 54 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

theorem checked : check (BinaryBall.generate 34) 3 = true := by native_decide

end UnitriangularModularDiameter.Exact.DoubleSweep
