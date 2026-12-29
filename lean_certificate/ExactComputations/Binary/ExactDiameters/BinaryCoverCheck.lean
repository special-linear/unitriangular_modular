module

public import BinaryBall
meta import BinaryBall

/-! # The finite tests for the binary size-nine lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BinaryBall

theorem checked : certificate 34 = true := by native_decide

end UnitriangularModularDiameter.Exact.BinaryBall
