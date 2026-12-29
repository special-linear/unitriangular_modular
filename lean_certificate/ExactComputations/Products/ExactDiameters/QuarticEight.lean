module

public import FrameDrive
meta import FrameDrive

/-! # Checking the inner column cost 8 modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

theorem quarticEight : check4 3 [8] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
