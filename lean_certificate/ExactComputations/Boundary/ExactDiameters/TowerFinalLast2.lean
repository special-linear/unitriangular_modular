module

public import BinaryBatches
meta import BinaryBatches

/-! # Boundary tests above total cost 14, interval 3 of 8 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem checkedFinalLast2 :
    Intervals.queue (Fast.cached (BinaryBall.generate 34) keys11 (suite 7 15 0 6 0 1) 15) 68719476736 16777216 512 2 = true := by native_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
