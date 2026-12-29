module

public import SevenStack
meta import SevenStack

/-! # Checking the lift of cost twelve modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

theorem checkedTwelve : liftBand (tables 6) 12 2 [4,5,6,7,8,9,10,11] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
