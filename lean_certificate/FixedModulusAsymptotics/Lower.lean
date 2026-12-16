module

public import FixedModulusDiameter.Asymptotics

/-!
# Lower bounds for cₘ

The identifiers follow the theorem index in `unitriangular-diameter-asymptotics.md`.
As in Appendix A, the eight-place decimals are exact multiples of 10⁻⁸.
-/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

/-- The general bound (§§2–3, F2 and A5). The logarithmic term uses 6.34. -/
theorem LG {m : ℕ} (hm : 2 ≤ m) :
    max (1 / 2) (Real.log m / (2 * Real.log (317 / 50))) ≤ lowerCoefficient m := by
  sorry

/-- The binary weighted trace bound (§4, W10). -/
theorem L2 : (50364627 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 2 := by
  sorry

/-- The binary bound transferred by reduction modulo 2 (§1, G1). -/
theorem L4 : (50364627 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 4 := by
  sorry

/-! ## Weighted trace bounds (§4, W10) -/

theorem L5 : (52541441 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 5 := by
  sorry

theorem L6 : (54818643 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 6 := by
  sorry

theorem L7 : (56957375 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 7 := by
  sorry

theorem L8 : (58930374 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 8 := by
  sorry

theorem L9 : (60737598 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 9 := by
  sorry

theorem L10 : (62409121 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 10 := by
  sorry

end UnitriangularModularDiameter.FixedModulus
