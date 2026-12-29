module

public import FrameSeven
meta import FrameSeven

/-! # Upper labels for the last-column kernel in size 7 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

open SizeSeven

theorem labels_7_5 :
    valid (ops 4) (chart (ops 4)) (generate (ops 4) (chart (ops 4)) 22) 22 = true := by
  native_decide

end UnitriangularModularDiameter.Exact.Frames
