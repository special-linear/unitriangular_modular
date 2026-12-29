module

public import FrameSeven
meta import FrameSeven
public import FrameFilter
meta import FrameFilter

/-! # Column costs for size 7 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

open SizeSeven

theorem bands_7_5 : check (ops 4) 22 31 12 3 9718979
    [] [9,10,11,12] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames
