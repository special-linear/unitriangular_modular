module

public import BinaryStrips
meta import BinaryStrips

/-! # Descent on the leading block and verification of the two sweeping paths -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

theorem checked_labels : labels (BinaryBall.generate 34) = true := by native_decide

theorem checked_plans : valid = true := by native_decide

theorem costs9 : ∀ i : Fin 256, (prepare 8 i.val).cost ≤ 15 := by native_decide

theorem costs10 : ∀ i : Fin 512, (prepare 9 i.val).cost ≤ 17 := by native_decide

end UnitriangularModularDiameter.Exact.DoubleSweep
