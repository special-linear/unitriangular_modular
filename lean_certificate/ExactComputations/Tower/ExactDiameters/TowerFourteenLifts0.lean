module

public import BinaryIntervals
meta import BinaryIntervals

/-! # Both lifts at total cost 14, interval 1 of 2 (lifts) -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem checkedFourteenLifts0 :
    Intervals.part (Intervals.lifts (BinaryBall.generate 34) keys11 (suite 8 14 5 6 3 1) 14 12 2 2 [8,9,10,11]) 268435456 134217728 3 0 = true := by native_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
