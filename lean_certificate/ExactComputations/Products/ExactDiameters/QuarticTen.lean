module

public import QuarticWords
meta import QuarticWords

/-! # Checking the inner column cost 10 modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem quarticTen : wordCheck 3 [10] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
