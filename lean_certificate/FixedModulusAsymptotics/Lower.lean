module

public import FixedModulusAsymptotics.Reduction
import FixedModulusAsymptotics.Closure
import FixedModulusAsymptotics.Weighted
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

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
  refine max_le ((le_max_left _ _).trans (lowerCoefficient_ge hm)) ?_
  apply lower_of_quadratic hm _
    (-(Real.log m / 2 + Real.log (21 / 10)) / Real.log (317 / 50))
  intro n hn
  have h := lemma13 (n := n) (by omega) hm (by norm_num) (by norm_num) (by norm_num)
    (Syllables.Refined.weight n m)
  norm_num at h
  refine le_trans ?_ h
  rw [Nat.cast_choose_two]
  have h₁ := Real.log_pos (show (1 : ℝ) < 317 / 50 by norm_num)
  have h₂ := Real.log_pos (show (1 : ℝ) < 21 / 10 by norm_num)
  field_simp
  linarith

open Traces

set_option maxHeartbeats 2500000

/-- The binary weighted trace bound (§4, W10). -/
theorem L2 : (50364627 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 2 := by
  have hw := estimate (t := 6036217303/10^12) .row2 (by norm_num) (by norm_num)
    (by norm_num [lee,Finset.sum_range_succ])
  refine certify 7 7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw <;>
    norm_num [partialLog, Finset.sum_range_succ]

/-- The binary bound transferred by reduction modulo 2 (§1, G1). -/
theorem L4 : (50364627 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 4 := by
  exact L2.trans (lowerCoefficient_dvd (by decide) (by decide) (by decide))

/-! ## Weighted trace bounds (§4, W10) -/

theorem L5 : (52541441 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 5 := by
  have hw := estimate (t := 12660231362/10^12) .row5 (by norm_num) (by norm_num)
    (by norm_num [lee,Finset.sum_range_succ])
  refine certify 6 6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw <;>
    norm_num [partialLog, Finset.sum_range_succ]

theorem L6 : (54818643 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 6 := by
  have hw := estimate (t := 20412414097/10^12) .row6 (by norm_num) (by norm_num)
    (by norm_num [lee,Finset.sum_range_succ])
  refine certify 6 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw <;>
    norm_num [partialLog, Finset.sum_range_succ]

theorem L7 : (56957375 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 7 := by
  have hw := estimate (t := 28278256334/10^12) .row7 (by norm_num) (by norm_num)
    (by norm_num [lee,Finset.sum_range_succ])
  refine certify 5 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw <;>
    norm_num [partialLog, Finset.sum_range_succ]

theorem L8 : (58930374 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 8 := by
  have hw := estimate (t := 34661869342/10^12) .row8 (by norm_num) (by norm_num)
    (by norm_num [lee,Finset.sum_range_succ])
  refine certify 5 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw <;>
    norm_num [partialLog, Finset.sum_range_succ]

theorem L9 : (60737598 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 9 := by
  have hw := estimate (t := 38961125238/10^12) .row9 (by norm_num) (by norm_num)
    (by norm_num [lee,Finset.sum_range_succ])
  refine certify 5 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw <;>
    norm_num [partialLog, Finset.sum_range_succ]

theorem L10 : (62409121 : ℝ) / 10 ^ 8 ≤ lowerCoefficient 10 := by
  have hw := estimate (t := 42752938856/10^12) .row10 (by norm_num) (by norm_num)
    (by norm_num [lee,Finset.sum_range_succ])
  refine certify 5 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw <;>
    norm_num [partialLog, Finset.sum_range_succ]

end UnitriangularModularDiameter.FixedModulus
