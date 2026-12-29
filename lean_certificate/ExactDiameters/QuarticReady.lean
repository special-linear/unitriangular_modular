module

public import FrameCenter
meta import FrameCenter

/-! # Outer columns and signed middle factors in size 8 modulo 4 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

theorem center_8_4 :
    Center.certified (SizeSeven.ops 3) (SizeEight.ops 3) (SizeEight.interior 3) 2 21 = true := by native_decide

theorem extreme_8_4 :
    Center.lastColumns (SizeEight.ops 3) (plans (SizeEight.ops 3) 14) 14 2 = true := by native_decide

theorem ready_8_4 :
    ready (SizeSeven.ops 3) (SizeEight.ops 3) 12 14 357631 = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
