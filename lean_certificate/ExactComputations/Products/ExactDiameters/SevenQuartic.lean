module

public import FrameSeven
meta import FrameSeven

/-! # Upper labels for the last-column kernel in size 7 modulo 4 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

open SizeSeven

theorem labels_7_4 :
    valid (ops 3) (chart (ops 3)) (generate (ops 3) (chart (ops 3)) 22) 22 = true := by
  native_decide

end UnitriangularModularDiameter.Exact.Frames
