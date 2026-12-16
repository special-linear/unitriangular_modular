module

public import UnitriangularModularDiameter.Basic
import FixedModulusDiameter.Binary
import FixedModulusDiameter.Lower
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

/-!
# Diameter bounds for fixed moduli (§3, Propositions 1–3)

Here `n` is the matrix size, so the existing Cayley graph has `n - 1` colors.
The integer bounds use its extended diameter directly.
-/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {n m : ℕ}

/-- The paper's D(n, m) in real-valued inequalities and limits. For m ≥ 2
the graph is finite and connected, so its extended diameter is finite. -/
noncomputable def D (n m : ℕ) : ℝ :=
  (diameter (n - 1) m).toNat

private theorem floors (hn : 2 ≤ n) : n ^ 2 / 2 = n.choose 2 + n / 2 := by
  rw [Nat.choose_two_right]
  obtain ⟨k, hk⟩ : ∃ k, n * (n - 1) = 2 * k := by
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact ⟨k * (n - 1), by rw [← mul_assoc, two_mul, ← hk]⟩
    · exact ⟨n * k, by rw [show n - 1 = 2 * k by omega, mul_left_comm]⟩
  have he : n ^ 2 = n * (n - 1) + n := by
    rw [sq, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- Proposition 1. The universal lower bound and its binomial form. -/
theorem proposition1 (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (n ^ 2 / 2 : ℕ) ≤ diameter (n - 1) m ∧
      n ^ 2 / 2 = n.choose 2 + n / 2 := by
  refine ⟨?_, floors (by omega)⟩
  rw [floors (by omega)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact Pivots.universal hn hm

/-- Proposition 2. A prime divisor at least five improves the linear term. -/
theorem proposition2 (hn : 2 ≤ n) (hm : 2 ≤ m) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p ∣ m) :
    (n ^ 2 / 2 + (n - 1) / 2 : ℕ) ≤ diameter (n - 1) m ∧
      n ^ 2 / 2 + (n - 1) / 2 = n.choose 2 + n - 1 := by
  refine ⟨?_, by rw [floors hn]; omega⟩
  by_cases ht : n = 2
  · subst n
    apply le_trans _ (remark1_diameter_lower_bound (by omega : 0 < m))
    have h : p ≤ m := Nat.le_of_dvd (by omega) hpm
    norm_cast
    unfold q
    omega
  rw [floors hn]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact Pivots.strengthened (by omega) hp hp5 hpm

/-- Proposition 3. The binary upper bound with k = ⌊log₂ m⌋. -/
theorem proposition3 (hn : 2 ≤ n) (hm : 2 ≤ m) :
    let k := Nat.log 2 m
    diameter (n - 1) m ≤ (k * (n - 1) * (n - 2) + 2 ^ k * (n - 1) : ℕ) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact Binary.upper d hm

end UnitriangularModularDiameter.FixedModulus
