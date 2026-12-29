module

public import SixTables
meta import SixTables

/-! # Distance labels and costs thirteen through seventeen modulo twelve -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

/-- Split the two largest column sets by the parity of their index so that
only one half of the row masks has to be retained at a time. -/
def outer12 : List (Nat × Nat) := [(13,2),(14,2),(15,1),(16,1),(17,1)]

set_option maxHeartbeats 0 in
theorem checked_outer12 : Tables.check 11 26 35 17 3 2090239 keys12 outer12 = true := by native_decide

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
