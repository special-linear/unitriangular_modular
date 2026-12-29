module

public import FrameCenter
meta import FrameCenter

/-! # Outer columns and signed middle factors in size 9 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

theorem center_9_3 :
    Center.certified (SizeEight.ops 2) (SizeNine.ops 2) (SizeNine.interior 2) 1 22 = true := by native_decide

theorem extreme_9_3 :
    Center.lastColumns (SizeNine.ops 2) (plans (SizeNine.ops 2) 15) 15 1 = true := by native_decide

theorem ready_9_3 :
    ready (SizeEight.ops 2) (SizeNine.ops 2) 13 15 4498126 = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
