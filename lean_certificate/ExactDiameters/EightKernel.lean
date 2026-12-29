module

public import FrameEight
meta import FrameEight

/-! # Upper labels for the last-column kernel in size 8 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

open SizeEight

theorem labels_8_3 :
    valid (ops 2) (chart (ops 2)) (generate (ops 2) (chart (ops 2)) 24) 24 = true := by
  native_decide

end UnitriangularModularDiameter.Exact.Frames
