module

public import FrameCenter
meta import FrameCenter

/-! # Testing the highest column cost in size 8 modulo 4 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

theorem middle_8_4 :
    (let d := quartic 3
     let f := conclude (SizeSeven.ops 3) (SizeEight.ops 3) (SizeSeven.products 3) (SizeEight.products 3)
       (SizeEight.adjacent 3) d 30 39 []
     Center.check (SizeSeven.ops 3) (SizeEight.interior 3) (SizeSeven.products 3) d.chart d.labels
       21 39 2 2 f) = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
