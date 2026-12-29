module

public import SixPacked
meta import SixPacked

/-! # Distance labels and costs nine through eleven modulo twelve -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

/-- For each cost, specify the number of residue classes tested separately. -/
def low12 : List (Nat × Nat) := [(9,1),(10,2),(11,3)]

theorem checked_low12 : check 11 26 35 17 3 2090239 keys12 low12 = true := by native_decide

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
