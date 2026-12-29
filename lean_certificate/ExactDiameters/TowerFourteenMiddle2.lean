module

public import BinaryIntervals
meta import BinaryIntervals

/-! # Both lifts at total cost 14, interval 3 of 4 (middle) -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem checkedFourteenMiddle2 :
    Intervals.part (Intervals.middle (BinaryBall.generate 34) keys11 (suite 8 14 5 6 3 1) 14 12 2) 268435456 67108864 4 2 = true := by native_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
