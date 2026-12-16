module

public import FixedModulusDiameter.AdmissibleWords
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup

/-!
# Quadratic growth and leading coefficients (§3)

The limits defining cₘ and Cₘ vary the matrix size n at fixed m.
The logarithmic growth statements then vary the modulus m.
-/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

variable {m : ℕ}

/-- The lower leading coefficient cₘ. -/
noncomputable def lowerCoefficient (m : ℕ) : ℝ :=
  liminf (fun n : ℕ => D n m / (n : ℝ) ^ 2) atTop

/-- The upper leading coefficient Cₘ. -/
noncomputable def upperCoefficient (m : ℕ) : ℝ :=
  limsup (fun n : ℕ => D n m / (n : ℝ) ^ 2) atTop

/-- Proposition 3, asymptotic conclusion. -/
theorem proposition3_limsup (hm : 2 ≤ m) :
    upperCoefficient m ≤ (Nat.log 2 m : ℝ) := by
  sorry

/-- The lower bounds from Proposition 1 and Corollary 6 after normalization. -/
theorem lowerCoefficient_ge (hm : 2 ≤ m) :
    max (1 / 2) (Real.log m / (2 * Real.log (641 / 100))) ≤ lowerCoefficient m := by
  sorry

/-- For each fixed modulus, the diameter grows quadratically in n. -/
theorem diameter_isTheta (hm : 2 ≤ m) :
    (fun n : ℕ => D n m) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

/-- The lower leading coefficient grows logarithmically in m. -/
theorem lowerCoefficient_isTheta :
    lowerCoefficient =Θ[atTop] (fun m : ℕ => Real.log m) := by
  sorry

/-- The upper leading coefficient grows logarithmically in m. -/
theorem upperCoefficient_isTheta :
    upperCoefficient =Θ[atTop] (fun m : ℕ => Real.log m) := by
  sorry

end UnitriangularModularDiameter.FixedModulus
