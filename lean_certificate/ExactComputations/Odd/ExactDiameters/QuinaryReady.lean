module

public import FrameCenter
meta import FrameCenter

/-! # Outer columns and signed middle factors in size 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

theorem center_8_5 :
    Center.certified (SizeSeven.ops 4) (SizeEight.ops 4) (SizeEight.interior 4) 2 21 = true := by native_decide

theorem extreme_8_5 :
    Center.lastColumns (SizeEight.ops 4) (plans (SizeEight.ops 4) 14) 14 2 = true := by native_decide

theorem ready_8_5 :
    ready (SizeSeven.ops 4) (SizeEight.ops 4) 12 14 9718979 = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
