module

public import FixedModulusDiameter.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Weights of admissible words (§3, Lemmas 13–14 and Corollary 6) -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {d n m : ℕ}

/-- Among words with the same value, minimize length first and then the list
of colors in lexicographic order. All ties in the signs are admissible. -/
def Admissible (m : ℕ) (w : Word d) : Prop :=
  ∀ v : Word d, v.eval m = w.eval m →
    w.length ≤ v.length ∧ (w.length = v.length → w.map Prod.fst ≤ v.map Prod.fst)

/-- The set Wᵢ of nonempty admissible words starting with color i and
using only colors at most i. Lean color i has paper index i.val + 1. -/
def W (m : ℕ) (i : Fin d) : Set (Word d) :=
  {w | Admissible m w ∧ w.head?.map Prod.fst = some i ∧ w.SupportedOn (Finset.Iic i)}

/-- The same R bounds the total weight of Wᵢ for every i. Using `HasSum`
includes convergence in the assertion about the sum. -/
def WeightBound (n m : ℕ) (t R : ℝ) : Prop :=
  ∀ i : Fin (n - 1), ∃ r : ℝ, HasSum (fun w : W m i => t ^ w.val.length) r ∧ r ≤ R

/-- Lemma 13. A uniform weight bound gives a logarithmic lower bound. -/
theorem lemma13 (hn : 2 ≤ n) (hm : 2 ≤ m) {t R : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hR : 0 < R) (h : WeightBound n m t R) :
    ((n.choose 2 : ℝ) * Real.log m - (n - 1 : ℝ) * Real.log (1 + R)) /
      Real.log (1 / t) ≤ D n m := by
  sorry

/-- Lemma 14. Sufficient conditions for the uniform bound on Wᵢ.
Here p and q are real bounds on suffix weights. -/
theorem lemma14 (hn : 2 ≤ n) (hm : 2 ≤ m) {t p q : ℝ}
    (ht : 0 < t) (ht3 : t < 1 / 3) (hp : 0 < p) (hq : 0 < q) :
    let s := 2 * t
    let ℓ := 2 * t ^ 2 / (1 - t)
    let f := s + ℓ
    let Q := s * p + ℓ * q
    let R := (f + Q) / (1 - f)
    let S := Q * R + ℓ / 2 * (R ^ 2 + s + ℓ * (1 + R + q))
    let A := s / 2 * (R ^ 2 + f * (1 + (R + S) / 2))
    let B := s ^ 2 / 2 * (1 + R * (1 + R + p))
    S + A + B ≤ p → S + A ≤ q → WeightBound n m t R := by
  sorry

/-- Corollary 6. The constants 2.1 and 6.41 are exact rational numbers. -/
theorem corollary6 (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ((n.choose 2 : ℝ) * Real.log m - (n - 1 : ℝ) * Real.log (21 / 10)) /
      Real.log (641 / 100) ≤ D n m := by
  sorry

end UnitriangularModularDiameter.FixedModulus
