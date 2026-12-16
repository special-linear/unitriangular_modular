module

public import FixedModulusDiameter.Counting
import Mathlib.Tactic.NormNum

/-! # The uniform bound and the numerical corollary (§3) -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {n m : ℕ}

/-- Lemma 14. Sufficient conditions for the uniform bound on Wᵢ.
Here p and q are real bounds on suffix weights. The counting argument
works for any alphabet size and modulus. We retain the paper's range. -/
theorem lemma14 (_hn : 2 ≤ n) (_hm : 2 ≤ m) {t p q : ℝ}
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
  exact Syllables.uniform ht ht3 hp hq

/-- Corollary 6. The constants 2.1 and 6.41 are exact rational numbers. -/
theorem corollary6 (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ((n.choose 2 : ℝ) * Real.log m - (n - 1 : ℝ) * Real.log (21 / 10)) /
      Real.log (641 / 100) ≤ D n m := by
  have hw := lemma14 hn hm (t := 100 / 641) (p := 9 / 10) (q := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hw
  specialize hw (by norm_num) (by norm_num)
  have hw' : WeightBound n m (100 / 641) (11 / 10) := by
    intro i
    obtain ⟨r, hr, hr'⟩ := hw i
    exact ⟨r, hr, hr'.trans (by norm_num)⟩
  have h := lemma13 hn hm (by norm_num) (by norm_num) (by norm_num) hw'
  norm_num at h ⊢
  exact h

end UnitriangularModularDiameter.FixedModulus
