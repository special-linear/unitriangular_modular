module

public import FixedModulusAsymptotics.Upper.Radix.MeanGraph
import FixedModulusAsymptotics.Upper.Radix.DigitIncrement
import FixedModulusAsymptotics.Upper.Radix.Deletion
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false


namespace Radix

open Paths

/-- Radix-19 profiles and the twelfth increment. -/
theorem profiles : ∃ g : Graph, g.check := by
  exact ⟨_,P5.book.checked P5.labels P5.programs P5.closed P5.estimate⟩

/-- For fixed block sizes and modulus, the final partial block contributes
only an additive constant. -/
theorem lift {r : ℝ} (hr : 0 ≤ r) (hd : DigitPrice r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      D n m ≤ D (n-1) m + (r+ε) * Nat.log 19 m * n + K := by
  filter_upwards [Lift.eventual_cost hr hd ε he,eventually_ge_atTop 1] with m hc hm
  let : NeZero m := ⟨by omega⟩
  exact Lift.recurrence (by positivity) hc

theorem upper {r : ℝ} (hr : 0 ≤ r) (hd : DigitPrice r) :
    limsup (fun m : ℕ => upperCoefficient m / Real.log m) atTop ≤
      r / Real.log 19 / 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 19)
  apply upper_of_lift (div_nonneg hr hp.le)
  intro ε he
  filter_upwards [lift hr hd (ε * Real.log 19) (by positivity),eventually_ge_atTop 2]
    with m hm hm'
  obtain ⟨K,hK⟩ := hm
  refine ⟨1,K,?_⟩
  have hl : (Nat.log 19 m:ℝ)*Real.log 19 ≤ Real.log m := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 19 (by omega : m ≠ 0)
  filter_upwards [hK,eventually_ge_atTop 2] with n hn hn'
  refine ⟨1,le_rfl,le_rfl,hn',hn.trans ?_⟩
  simp only [Nat.cast_one,mul_one]
  apply add_le_add_left
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = (r/Real.log 19 + ε) * ((Nat.log 19 m:ℝ)*Real.log 19) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Radix

end UnitriangularModularDiameter.FixedModulus
