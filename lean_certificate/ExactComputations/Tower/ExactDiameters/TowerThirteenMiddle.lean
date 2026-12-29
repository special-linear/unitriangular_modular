module

public import BinaryIntervals
meta import BinaryIntervals

/-! # Both lifts at total cost 13 (middle) -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem checkedThirteenMiddle :
    Intervals.part (Intervals.middle (BinaryBall.generate 34) keys11 (suite 9 13 5 6 3 1) 13 13 2) 268435456 268435456 3 0 = true := by native_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
