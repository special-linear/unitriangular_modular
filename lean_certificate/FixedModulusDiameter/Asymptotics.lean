module

public import FixedModulusDiameter.AdmissibleWords
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic

/-!
# Quadratic growth and leading coefficients (§3)

The limits defining cₘ and Cₘ vary the matrix size n at fixed m.
The logarithmic growth statements then vary the modulus m.
-/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter
open scoped Topology

set_option autoImplicit false

variable {m : ℕ}

/-- The lower leading coefficient cₘ. -/
noncomputable def lowerCoefficient (m : ℕ) : ℝ :=
  liminf (fun n : ℕ => D n m / (n : ℝ) ^ 2) atTop

/-- The upper leading coefficient Cₘ. -/
noncomputable def upperCoefficient (m : ℕ) : ℝ :=
  limsup (fun n : ℕ => D n m / (n : ℝ) ^ 2) atTop

private theorem upper_estimate (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    D n m ≤ (Nat.log 2 m : ℝ) * (n : ℝ) ^ 2 + 2 ^ Nat.log 2 m * (n : ℝ) := by
  let k := Nat.log 2 m
  have h : (diameter (n - 1) m).toNat ≤ k * n ^ 2 + 2 ^ k * n := by
    refine (ENat.toNat_le_of_le_natCast (proposition3 hn hm)).trans ?_
    rw [sq, ← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
      (Nat.sub_le n 2)) (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
  unfold D
  exact_mod_cast h

private theorem lower_estimate (hm : 2 ≤ m) {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * (n - 1 : ℝ) / 2 ≤ D n m := by
  have hf : diameter (n - 1) m ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (proposition3 (by omega) hm)
  obtain ⟨hl, he⟩ := proposition1 hn hm
  rw [he, ← ENat.natCast_toNat hf] at hl
  have h : n.choose 2 ≤ (diameter (n - 1) m).toNat :=
    (Nat.le_add_right _ _).trans (by exact_mod_cast hl)
  rw [← Nat.cast_choose_two]
  unfold D
  exact_mod_cast h

private theorem linear_limit (a b : ℝ) :
    Tendsto (fun n : ℕ => a + b / (n : ℝ)) atTop (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).add
    (tendsto_const_nhds (x := b) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem eventual_upper (hm : 2 ≤ m) :
    ∀ᶠ n : ℕ in atTop, D n m / (n : ℝ) ^ 2 ≤
      (Nat.log 2 m : ℝ) + 2 ^ Nat.log 2 m / (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ (by positivity)]
  refine (upper_estimate hm hn).trans_eq ?_
  field_simp

private theorem bounded_upper (hm : 2 ≤ m) :
    atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ => D n m / (n : ℝ) ^ 2) :=
  (linear_limit _ _).isBoundedUnder_le.mono_le (eventual_upper hm)

private theorem bounded_lower (m : ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => D n m / (n : ℝ) ^ 2) :=
  isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun _ => by unfold D; positivity)

private theorem coefficient_le (hm : 2 ≤ m) : lowerCoefficient m ≤ upperCoefficient m :=
  liminf_le_limsup (bounded_upper hm) (bounded_lower m)

/-- Proposition 3, asymptotic conclusion. -/
theorem proposition3_limsup (hm : 2 ≤ m) :
    upperCoefficient m ≤ (Nat.log 2 m : ℝ) := by
  exact (limsup_le_limsup (eventual_upper hm)
    (bounded_lower m).isCoboundedUnder_le (linear_limit _ _).isBoundedUnder_le).trans_eq
      (linear_limit _ _).limsup_eq

private theorem lower_of_quadratic (hm : 2 ≤ m) (a b : ℝ)
    (h : ∀ n : ℕ, 3 ≤ n → a * (n : ℝ) ^ 2 + b * n ≤ D n m) :
    a ≤ lowerCoefficient m := by
  refine (linear_limit a b).liminf_eq.symm.le.trans (liminf_le_liminf ?_
    (linear_limit a b).isBoundedUnder_ge (bounded_upper hm).isCoboundedUnder_ge)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (h n hn)
  field_simp

/-- The lower bounds from Proposition 1 and Corollary 6 after normalization. -/
theorem lowerCoefficient_ge (hm : 2 ≤ m) :
    max (1 / 2) (Real.log m / (2 * Real.log (641 / 100))) ≤ lowerCoefficient m := by
  apply max_le
  · apply lower_of_quadratic hm _ (-1 / 2)
    intro n hn
    linarith [lower_estimate hm hn]
  · apply lower_of_quadratic hm _
      (-(Real.log m / 2 + Real.log (21 / 10)) / Real.log (641 / 100))
    intro n hn
    refine le_trans ?_ (corollary6 (by omega) hm)
    rw [Nat.cast_choose_two]
    have h₁ := Real.log_pos (show (1 : ℝ) < 641 / 100 by norm_num)
    have h₂ := Real.log_pos (show (1 : ℝ) < 21 / 10 by norm_num)
    field_simp
    linarith

/-- For each fixed modulus, the diameter grows quadratically in n. -/
theorem diameter_isTheta (hm : 2 ≤ m) :
    (fun n : ℕ => D n m) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound ((Nat.log 2 m : ℝ) + 2 ^ Nat.log 2 m)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hd : 0 ≤ D n m := by unfold D; positivity
    rw [Real.norm_of_nonneg hd, Real.norm_of_nonneg (sq_nonneg _), add_mul]
    exact (upper_estimate hm hn).trans (by gcongr; nlinarith)
  · apply Asymptotics.IsBigO.of_bound 4
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
    have hd : 0 ≤ D n m := by unfold D; positivity
    rw [Real.norm_of_nonneg hd, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [lower_estimate hm hn]

private theorem coefficient_isTheta (c : ℕ → ℝ)
    (hc : ∀ m, 2 ≤ m → lowerCoefficient m ≤ c m ∧ c m ≤ upperCoefficient m) :
    c =Θ[atTop] (fun m : ℕ => Real.log m) := by
  have h₁ := Real.log_pos (show (1 : ℝ) < 641 / 100 by norm_num)
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  constructor
  · apply Asymptotics.IsBigO.of_bound (1 / Real.log 2)
    filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨hl, hu⟩ := hc m hm
    have hpos := (le_max_left _ _).trans ((lowerCoefficient_ge hm).trans hl)
    have hlm := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega))
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ c m), Real.norm_of_nonneg hlm,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ h₂]
    have hp : (2 : ℝ) ^ Nat.log 2 m ≤ m := by
      exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
    have he := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at he
    exact (mul_le_mul_of_nonneg_right (hu.trans (proposition3_limsup hm)) h₂.le).trans he
  · apply Asymptotics.IsBigO.of_bound (2 * Real.log (641 / 100))
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hl := (lowerCoefficient_ge hm).trans (hc m hm).1
    have hlm := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega))
    rw [Real.norm_of_nonneg hlm, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp
      (((le_max_right _ _).trans hl).trans (Real.le_norm_self _))

/-- The lower leading coefficient grows logarithmically in m. -/
theorem lowerCoefficient_isTheta :
    lowerCoefficient =Θ[atTop] (fun m : ℕ => Real.log m) := by
  exact coefficient_isTheta _ fun _ hm => ⟨le_rfl, coefficient_le hm⟩

/-- The upper leading coefficient grows logarithmically in m. -/
theorem upperCoefficient_isTheta :
    upperCoefficient =Θ[atTop] (fun m : ℕ => Real.log m) := by
  exact coefficient_isTheta _ fun _ hm => ⟨coefficient_le hm, le_rfl⟩

end UnitriangularModularDiameter.FixedModulus
