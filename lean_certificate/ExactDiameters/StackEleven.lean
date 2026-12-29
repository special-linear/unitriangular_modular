module

public import SevenStack
meta import SevenStack

/-! # Checking the lift of cost eleven modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

theorem checkedEleven : liftBand (tables 6) 11 2 [5,6,7,8,9,10,11] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
