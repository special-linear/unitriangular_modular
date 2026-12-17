module

public import FixedModulusAsymptotics.Summation
import FixedModulusAsymptotics.Batch
import FixedModulusAsymptotics.Prices
import FixedModulusAsymptotics.Triple
import FixedModulusAsymptotics.Seven
import FixedModulusAsymptotics.Ternary
import FixedModulusAsymptotics.Mean
import FixedModulusAsymptotics.PathBound
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import FixedModulusAsymptotics.Checks
import Mathlib.Tactic.NormNum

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

open Prices

/-- Binary masks (§10, B6). -/
theorem U2 : upperCoefficient 2 ≤ 373 / 400 := by
  have h : Available 2 binary := by sorry
  refine (h.upper (by norm_num) binary_price).trans ?_
  norm_num

/-- The ternary estimate from §8, M3.3. -/
theorem U3 : upperCoefficient 3 ≤ 291 / 352 := by
  have h : Available 3 field3 := by sorry
  refine (h.upper (by norm_num) field3_price).trans ?_
  norm_num

/-- The sharper ternary estimate from §7 of `ternary-diameter.md`. -/
theorem U3_ternary : upperCoefficient 3 ≤ 81409 / 101262 := by
  have h : Available 3 tokens := by sorry
  refine (h.upper (by norm_num) token_price).trans ?_
  norm_num

theorem U4 : upperCoefficient 4 ≤ 51 / 52 := by
  have h : Available 4 intervals := by sorry
  refine (h.upper (by norm_num) interval_price).trans ?_
  norm_num

theorem U5 : upperCoefficient 5 ≤ 67 / 72 := by
  have h : Available 5 field5 := by sorry
  refine (h.upper (by norm_num) field5_price).trans ?_
  norm_num

/-- The indexed U6 bound. Section 9.4 derives it via the stronger 123/104. -/
theorem U6 : upperCoefficient 6 ≤ 2599 / 2196 := by
  have h : Available 6 parity := by sorry
  refine (h.upper (by norm_num) parity_price).trans ?_
  norm_num

theorem U7 : upperCoefficient 7 ≤ 1007 / 1008 := by
  have h : Available 7 field7 := by sorry
  refine (h.upper (by norm_num) field7_price).trans ?_
  norm_num

theorem U8 : upperCoefficient 8 ≤ 31 / 24 := by
  have h : Available 8 oddCount := by sorry
  refine (h.upper (by norm_num) odd_price).trans ?_
  norm_num

/-- M9. First let n grow with h² active rows per block, then let h grow. -/
theorem U9 : upperCoefficient 9 ≤ 11 / 9 := by
  apply ge_of_tendsto (linear_limit (11/9) 324)
  filter_upwards [Filter.eventually_ge_atTop 1] with h hh
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  have hu := Paths.of_cost (m := 9) (a := 18*h) (b := Nine.rate h) (Nine.linear h)
    (by omega) (fun d g => Nine.reduce h hh d le_rfl g (by intro i hi; omega))
  apply hu.trans_eq
  simp only [Nine.rate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

/-! ## Finite path bounds (§5, P4) -/

theorem U10 : upperCoefficient 10 ≤ 3 / 2 := by
  refine (Paths.c10.upper Paths.check10).trans ?_
  change (6 : ℝ) / (2 * (2 * 1 : ℕ)) ≤ _
  norm_num

theorem U11 : upperCoefficient 11 ≤ 6 / 5 := by
  refine (Paths.c11.upper Paths.check11).trans ?_
  change (12 : ℝ) / (2 * (1 * 5 : ℕ)) ≤ _
  norm_num

theorem U12 : upperCoefficient 12 ≤ 5 / 3 := by
  refine (Paths.c12.upper Paths.check12).trans ?_
  change (20 : ℝ) / (2 * (2 * 3 : ℕ)) ≤ _
  norm_num

theorem U13 : upperCoefficient 13 ≤ 5 / 4 := by
  refine (Paths.c13.upper Paths.check13).trans ?_
  change (5 : ℝ) / (2 * (1 * 2 : ℕ)) ≤ _
  norm_num

theorem U14 : upperCoefficient 14 ≤ 7 / 4 := by
  refine (Paths.c14.upper Paths.check14).trans ?_
  change (21 : ℝ) / (2 * (3 * 2 : ℕ)) ≤ _
  norm_num

theorem U15 : upperCoefficient 15 ≤ 25 / 16 := by
  refine (Paths.c15.upper Paths.check15).trans ?_
  change (25 : ℝ) / (2 * (4 * 2 : ℕ)) ≤ _
  norm_num

theorem U16 : upperCoefficient 16 ≤ 11 / 6 := by
  refine (Paths.c16.upper Paths.check16).trans ?_
  change (44 : ℝ) / (2 * (4 * 3 : ℕ)) ≤ _
  norm_num

theorem U17 : upperCoefficient 17 ≤ 11 / 8 := by
  refine (Paths.c17.upper Paths.check17).trans ?_
  change (11 : ℝ) / (2 * (1 * 4 : ℕ)) ≤ _
  norm_num

theorem U19 : upperCoefficient 19 ≤ 7 / 4 := by
  refine (Paths.c19.upper Paths.check19).trans ?_
  change (7 : ℝ) / (2 * (1 * 2 : ℕ)) ≤ _
  norm_num

theorem U23 : upperCoefficient 23 ≤ 2 := by
  refine (Paths.c23.upper Paths.check23).trans ?_
  change (4 : ℝ) / (2 * (1 * 1 : ℕ)) ≤ _
  norm_num

/-- The radix-19 estimate (§6, R6). The outer limsup varies m after
the limsup in the matrix size defining Cₘ. Both logarithms are natural. -/
theorem UG :
    Filter.limsup (fun m : ℕ => upperCoefficient m / Real.log m) Filter.atTop ≤
      5157905671760816 / (2 * 19 ^ 12 * Real.log 19) := by
  obtain ⟨g,hg⟩ := Radix.profiles
  refine (Radix.upper (by unfold Radix.alpha; positivity) (g.mean hg)).trans_eq ?_
  unfold Radix.alpha
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 19)
  field_simp

end UnitriangularModularDiameter.FixedModulus
