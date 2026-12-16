module

public import FixedModulusDiameter.Asymptotics

/-!
# Upper bounds for Cₘ

The identifiers U2–U17, U19, U23, UB and UG follow the theorem index in
`unitriangular-diameter-asymptotics.md`.
-/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

/-- The general binary bound from §1, already proved in `FixedModulusDiameter`. -/
alias UB := proposition3_limsup

/-- Binary masks (§10, B6). -/
theorem U2 : upperCoefficient 2 ≤ 373 / 400 := by
  sorry

/-- The ternary estimate from §8, M3.3. -/
theorem U3 : upperCoefficient 3 ≤ 291 / 352 := by
  sorry

/-- The sharper ternary estimate from §7 of `ternary-diameter.md`. -/
theorem U3_ternary : upperCoefficient 3 ≤ 81409 / 101262 := by
  sorry

theorem U4 : upperCoefficient 4 ≤ 51 / 52 := by
  sorry

theorem U5 : upperCoefficient 5 ≤ 67 / 72 := by
  sorry

/-- The indexed U6 bound. Section 9.4 derives it via the stronger 123/104. -/
theorem U6 : upperCoefficient 6 ≤ 2599 / 2196 := by
  sorry

theorem U7 : upperCoefficient 7 ≤ 1007 / 1008 := by
  sorry

theorem U8 : upperCoefficient 8 ≤ 31 / 24 := by
  sorry

theorem U9 : upperCoefficient 9 ≤ 11 / 9 := by
  sorry

/-! ## Finite path bounds (§5, P4) -/

theorem U10 : upperCoefficient 10 ≤ 3 / 2 := by
  sorry

theorem U11 : upperCoefficient 11 ≤ 6 / 5 := by
  sorry

theorem U12 : upperCoefficient 12 ≤ 5 / 3 := by
  sorry

theorem U13 : upperCoefficient 13 ≤ 5 / 4 := by
  sorry

theorem U14 : upperCoefficient 14 ≤ 7 / 4 := by
  sorry

theorem U15 : upperCoefficient 15 ≤ 25 / 16 := by
  sorry

theorem U16 : upperCoefficient 16 ≤ 11 / 6 := by
  sorry

theorem U17 : upperCoefficient 17 ≤ 11 / 8 := by
  sorry

theorem U19 : upperCoefficient 19 ≤ 7 / 4 := by
  sorry

theorem U23 : upperCoefficient 23 ≤ 2 := by
  sorry

/-- The radix-19 estimate (§6, R6). The outer limsup varies m after
the limsup in the matrix size defining Cₘ. Both logarithms are natural. -/
theorem UG :
    Filter.limsup (fun m : ℕ => upperCoefficient m / Real.log m) Filter.atTop ≤
      5157905671760816 / (2 * 19 ^ 12 * Real.log 19) := by
  sorry

end UnitriangularModularDiameter.FixedModulus
