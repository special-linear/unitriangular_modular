module

public import BinaryIntervals
meta import BinaryIntervals

/-! # Both lifts at total cost 12 (lifts) -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem checkedTwelveLifts :
    Intervals.part (Intervals.lifts (BinaryBall.generate 34) keys11 (suite 10 12 5 6 3 1) 12 13 1 1 [10,11,12]) 268435456 268435456 3 0 = true := by native_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
