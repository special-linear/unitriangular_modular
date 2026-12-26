module

public import FixedModulusDiameter.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Variable batch sizes and the order of the two limits -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

/-- A batch removes between one and k dimensions at the stated cost.
The constant K and the threshold in n may depend on the modulus and rate. -/
def Deletions (m : ℕ) (rate : ℝ) : Prop :=
  ∃ (k : ℕ) (K : ℝ), ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ d < n ∧
    D n m ≤ D (n-d) m + rate * d * n + K

variable {m : ℕ} {r : ℝ}

/-- Telescope the variable batch sizes, absorbing the bounded square
of a batch size and the bounded terminal costs into a linear term. -/
theorem Deletions.quadratic (h : Deletions m r) (hr : 0 ≤ r) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → D n m ≤ r / 2 * (n : ℝ)^2 + B * n := by
  obtain ⟨k,K,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨A,hA⟩ := ((Set.finite_Iic N).image (fun n => D n m)).bddAbove
  let B := max A 0 + max K 0 + r / 2 * (k : ℝ)^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : N ≤ n
    · obtain ⟨d,hd,hk,hdn,hs⟩ := hN n h
      have hi := ih (n-d) (by omega) (by omega)
      rw [Nat.cast_sub hdn.le] at hi
      have hdk : (d : ℝ) ≤ k := by exact_mod_cast hk
      have hsq : r / 2 * (d : ℝ)^2 ≤ r / 2 * (k : ℝ)^2 := by gcongr
      have hdb := le_mul_of_one_le_right hb (show (1 : ℝ) ≤ d by exact_mod_cast hd)
      unfold B at hi hdb ⊢
      linarith [le_max_left K 0, le_max_right A 0]
    · have ha : D n m ≤ A := hA ⟨n,show n ≤ N by omega,rfl⟩
      have hnb := le_mul_of_one_le_right hb (show (1 : ℝ) ≤ n by exact_mod_cast hn)
      have : A ≤ B := by
        unfold B
        exact (le_max_left A 0).trans ((le_add_of_nonneg_right (le_max_right K 0)).trans
          (le_add_of_nonneg_right (by positivity)))
      exact (ha.trans (this.trans hnb)).trans (le_add_of_nonneg_left (by positivity))

theorem Deletions.upper (h : Deletions m r) (hr : 0 ≤ r) :
    upperCoefficient m ≤ r / 2 := by
  obtain ⟨B,hB⟩ := h.quadratic hr
  have ht := linear_limit (r / 2) B
  refine (limsup_le_limsup ?_ (bounded_lower m).isCoboundedUnder_le
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  exact (hB n hn).trans_eq (by field_simp)

/-- Pass to the limiting bound after choosing the prefix and batch sizes. -/
theorem upper_of_batches (hr : 0 ≤ r)
    (h : ∀ ε : ℝ, 0 < ε → Deletions m (r + ε)) : upperCoefficient m ≤ r / 2 := by
  by_contra! hlt
  have hh := (h (upperCoefficient m - r/2) (by linarith)).upper (by linarith)
  linarith

/-- Remove the errors in n first, then the error in the rate as m grows. -/
theorem upper_of_lift (hr : 0 ≤ r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, Deletions m ((r + ε) * Real.log m)) :
    limsup (fun m : ℕ => upperCoefficient m / Real.log m) atTop ≤ r / 2 := by
  have hb : atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ => upperCoefficient m / Real.log m) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hu := (le_max_left _ _).trans ((lowerCoefficient_ge hm).trans (coefficient_le hm))
    exact div_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
  by_contra! hlt
  obtain ⟨b,hbr,hbu⟩ := exists_between hlt
  apply hbu.not_ge
  apply limsup_le_of_le hb.isCoboundedUnder_le
  filter_upwards [h (b-r/2) (by linarith), eventually_ge_atTop 2] with m hd hm
  have hp := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast (show 1 < m by omega))
  apply le_of_lt
  apply (div_lt_iff₀ hp).mpr
  exact (hd.upper (mul_nonneg (by linarith) hp.le)).trans_lt
    (by nlinarith [mul_pos (sub_pos.mpr hbr) hp])

end UnitriangularModularDiameter.FixedModulus
