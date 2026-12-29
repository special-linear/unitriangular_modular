module

public import CompositeRows
meta import CompositeRows

/-! # Checking both residues at each seven-row column cost -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

theorem checkedComposite : checkFast 14348907 2 [9,10,11,12,15,14,13] = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
