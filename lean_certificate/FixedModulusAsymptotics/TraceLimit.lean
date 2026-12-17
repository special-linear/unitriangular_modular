module

public import FixedModulusDiameter.Asymptotics
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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


namespace Traces

open scoped Topology

set_option maxHeartbeats 1500000


/-- The nonzero syllable polynomial in W2, evaluated at a lower endpoint. -/
noncomputable def lee (m : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (m-1), t ^ (min (j+1) (m-(j+1)))

/-- W2 with the factorial, norm and missing-swap factors collected into
n^(K n). Any fixed K gives a negligible term in the normalized logarithm. -/
def TraceBound (m : ℕ) (z y t : ℝ) : Prop :=
  ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ((m : ℝ)*z/y) ^ (n.choose 2) * t ^ (diameter (n-1) m).toNat ≤ (n : ℝ) ^ (K*n)

theorem limit {m : ℕ} {z y t : ℝ} (hm : 2 ≤ m)
    (ht : 0 < t) (ht' : t < 1) (hz : 0 < z) (hy : 0 < y)
    (h : TraceBound m z y t) :
    Real.log (m*z/y) / (2 * Real.log (1/t)) ≤ lowerCoefficient m := by
  obtain ⟨K,h⟩ := h
  let L := Real.log (m*z/y)
  let H := Real.log (1/t)
  have hH : 0 < H := Real.log_pos ((one_lt_div ht).mpr ht')
  have htend : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun n : ℕ => L/(2*H) + (-L/(2*H))/n -
      ((K : ℝ)/H) * (Real.log n / n)) atTop (𝓝 (L/(2*H))) := by
    simpa using (linear_limit (L/(2*H)) (-L/(2*H))).sub (htend.const_mul ((K : ℝ)/H))
  refine hl.liminf_eq.symm.le.trans (liminf_le_liminf ?_
    hl.isBoundedUnder_ge (bounded_upper hm).isCoboundedUnder_ge)
  filter_upwards [h,eventually_ge_atTop 2] with n hn hn'
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh := Real.log_le_log (by positivity) hn
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_choose_two,Nat.cast_mul] at hh
  have he : Real.log t = -H := by simp [H,one_div]
  rw [he] at hh
  change _ * L + D n m * -H ≤ _ at hh
  field_simp
  linarith

noncomputable def partialLog (x : ℝ) :=
  ∑ i ∈ Finset.range 12, x ^ (2*i+1) / (2*(i : ℝ)+1)

/-- The atanh expansion from Appendix A on the interval [1,2]. -/
private theorem bracket {x : ℝ} (hx : 1 ≤ x) :
    let t := (x-1)/(x+1)
    2*partialLog t ≤ Real.log x ∧
    Real.log x ≤ 2*(partialLog t + t^25/(1-t^2)) := by
  intro t
  have h : 0 < x+1 := by linarith
  have h0 : 0 ≤ t := div_nonneg (by linarith) h.le
  have h1 : t < 1 := (div_lt_iff₀ h).mpr (by linarith)
  have he : (1+t)/(1-t) = x := by
    rw [div_eq_iff (by linarith : 1-t ≠ 0)]
    dsimp [t]
    field_simp
    ring
  have lo := Real.sum_range_le_log_div h0 h1 12
  have hi := Real.log_div_le_sum_range_add h0 h1 12
  rw [he] at lo hi
  change partialLog t ≤ _ at lo
  change _ ≤ partialLog t + t^25/(1-t^2) at hi
  constructor <;> linarith

private theorem log_two :
    (693147180559 : ℝ)/10^12 ≤ Real.log 2 ∧ Real.log 2 ≤ 693147180564/10^12 := by
  obtain ⟨h₁,h₂⟩ := bracket (x := 2) (by norm_num)
  exact ⟨le_trans (by norm_num [partialLog,Finset.sum_range_succ]) h₁,
    le_trans h₂ (by norm_num [partialLog,Finset.sum_range_succ])⟩

private theorem shift (k : ℕ) (x : ℝ) (hx : 1 ≤ x/2^k) :
    Real.log x = k * Real.log 2 + Real.log (x / 2^k) := by
  have h : 0 < x := by
    have := (le_div_iff₀ (by positivity)).mp hx
    exact lt_of_lt_of_le (by positivity) this
  rw [Real.log_div h.ne' (by positivity),Real.log_pow]
  ring

theorem certify {m : ℕ} {z y t c : ℝ} (k l : ℕ) (hm : 2 ≤ m)
    (ht : 0 < t) (ht' : t < 1) (hz : 0 < z) (hy : 0 < y) (hc : 0 ≤ c)
    (hx : 1 ≤ (m*z/y)/2^k) (hw : 1 ≤ (1/t)/2^l)
    (test : let x := (m*z/y)/2^k
            let w := (1/t)/2^l
            let u := (x-1)/(x+1)
            let v := (w-1)/(w+1)
            c*(2*(l*(693147180564/10^12 : ℝ) +
              2*(partialLog v+v^25/(1-v^2)))) ≤
            k*(693147180559/10^12 : ℝ)+2*partialLog u)
    (h : TraceBound m z y t) : c ≤ lowerCoefficient m := by
  apply le_trans _ (limit hm ht ht' hz hy h)
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos ((one_lt_div ht).mpr ht')))]
  rw [shift k _ hx,shift l _ hw]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left log_two.1
    (Nat.cast_nonneg k)) (bracket hx).1)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left log_two.2 (Nat.cast_nonneg l)) (bracket hw).2)
      (by norm_num)) hc).trans test

end Traces

end UnitriangularModularDiameter.FixedModulus
