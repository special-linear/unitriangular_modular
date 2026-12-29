module

public import FrameDrive
meta import FrameDrive

/-! # Checking the inner column costs 4, 5, 6, 7, 11 and 12 modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

theorem quarticEdges : check4 3 [4,5,6,7,11,12] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
