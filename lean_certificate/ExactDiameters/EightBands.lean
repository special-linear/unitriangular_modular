module

public import FrameEight
meta import FrameEight
public import FrameFilter
meta import FrameFilter

/-! # Column costs for size 8 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

open SizeEight

theorem bands_8_3 : check (ops 2) 24 33 13 3 4498126
    [1705166890128,1705167421569] [9,10,11,12,13] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames
