module

public import SixDirect
meta import SixDirect

/-! # Column coverage in size six modulo ten -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Direct

set_option autoImplicit false

theorem tenBands : check 9 24 32 15 3 156479
    [50050000000,50050400000,50055000000,50055400000,500005000000,500055000000,500055400000,550005000000] [8,9,10,11,12,13,14,15] = true := by native_decide

end UnitriangularModularDiameter.Exact.FoldedSix.Direct
