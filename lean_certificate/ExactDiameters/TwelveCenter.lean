module

public import SixPacked
meta import SixPacked

/-! # Distance labels and cost twelve modulo twelve -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

/-- For each cost, specify the number of residue classes tested separately. -/
def center12 : List (Nat × Nat) := [(12,3)]

theorem checked_center12 : check 11 26 35 17 3 2090239 keys12 center12 = true := by native_decide

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
