module

public import DeferredRows
meta import DeferredRows
public import ExactDiameters.OddKeys
meta import ExactDiameters.OddKeys

/-! # Checking the four outer costs for inner cost 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem quinaryEight :
    rows_8_5 keys_8_5 28 4 1 4 [11,10,9] [8] = true := by
  rw [← Joint.Deferred.quinary_eq]
  native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
