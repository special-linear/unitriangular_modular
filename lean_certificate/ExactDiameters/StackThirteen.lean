module

public import SevenStack
meta import SevenStack

/-! # Checking the lift of cost thirteen modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

theorem checkedThirteen : lastBand (tables 6) 2 = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
