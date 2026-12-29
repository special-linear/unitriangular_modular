module

public import OddBands
meta import OddBands
public import ExactDiameters.OddKeys
meta import ExactDiameters.OddKeys

/-! # Checking the four outer costs for inner cost 8 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem ternaryEight :
    rows_9_3 keys_9_3 28 4 0 4 [11,10,9] [8] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
