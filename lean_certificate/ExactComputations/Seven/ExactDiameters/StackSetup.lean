module

public import SevenStack
meta import SevenStack

/-! # Verified distances and column tables modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

theorem checkedSetup : ready (tables 6) = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
