module

public import UnitriangularModularDiameter.Basic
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

/-- Proposition 1. The universal lower bound and its binomial form. -/
theorem proposition1 (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (n ^ 2 / 2 : ℕ) ≤ diameter (n - 1) m ∧
      n ^ 2 / 2 = n.choose 2 + n / 2 := by
  sorry

/-- Proposition 2. A prime divisor at least five improves the linear term. -/
theorem proposition2 (hn : 2 ≤ n) (hm : 2 ≤ m) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p ∣ m) :
    (n ^ 2 / 2 + (n - 1) / 2 : ℕ) ≤ diameter (n - 1) m ∧
      n ^ 2 / 2 + (n - 1) / 2 = n.choose 2 + n - 1 := by
  sorry

/-- Proposition 3. The binary upper bound with k = ⌊log₂ m⌋. -/
theorem proposition3 (hn : 2 ≤ n) (hm : 2 ≤ m) :
    let k := Nat.log 2 m
    diameter (n - 1) m ≤ (k * (n - 1) * (n - 2) + 2 ^ k * (n - 1) : ℕ) := by
  sorry

end UnitriangularModularDiameter.FixedModulus
