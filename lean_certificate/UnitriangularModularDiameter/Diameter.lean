module

public import UnitriangularModularDiameter.Interleavings
public import UnitriangularModularDiameter.Reservoir
public import Mathlib.Data.Nat.Sqrt

/-! # The diameter criterion and integer feasibility (§1.5 and §2) -/

@[expose] public section

namespace UnitriangularModularDiameter

set_option autoImplicit false

variable {d m : ℕ}

/-- The ceiling of the square root, computed with Mathlib's integer square root. -/
def ceilSqrt (N : ℕ) : ℕ :=
  let r := N.sqrt
  if r * r = N then r else r + 1

def tau (m : ℕ) : ℕ := ceilSqrt (2 * (m - 1))

/-- Equation (9), with the inventories of a single reservoir. -/
def Reservoir.MeetsDiameterCriterion (R : Reservoir d m) : Prop :=
  ∀ c, R.inventory c + max (R.maxSignWeight c) (tau m + 1) ≤ q m

theorem normalize_first_superdiagonal (g : Unitriangular d m) (_hm : 0 < m) :
    ∃ (signs : Fin d → ℤˣ) (φ : MulAut (Unitriangular d m)),
      (∀ h, matrix (φ h) = signDiagonal m signs * matrix h * signDiagonal m signs) ∧
      (∀ u v, (cayleyGraph d m).Adj (φ u) (φ v) ↔ (cayleyGraph d m).Adj u v) ∧
      ∀ c, (firstSuperdiagonal (φ g) c).val ≤ q m := by
  sorry

/-- The shortest length at least τ and |a| with the parity of a. -/
def completionCount (m : ℕ) (a : ℤ) : ℕ :=
  let lower := max (tau m) a.natAbs
  if Int.ModEq 2 (lower : ℤ) a then lower else lower + 1

theorem reservoir_completion_counts (R : Reservoir d m) (_h : R.MeetsDiameterCriterion)
    (target : Fin d → ℕ) (_htarget : ∀ c, target c ≤ q m) :
    ∃ signs : ReservoirSigns d, ∀ c,
      let a := (target c : ℤ) - (R.word signs 0).netInventory c
      let T := completionCount m a
      AdmissibleCounts T a ∧ tau m ≤ T ∧ R.inventory c + T ≤ q m := by
  sorry

theorem reservoir_word_representation (R : Reservoir d m) (_hm : 0 < m)
    (_h : R.MeetsDiameterCriterion) (g : Unitriangular d m)
    (_hg : ∀ c, (firstSuperdiagonal g c).val ≤ q m) :
    ∃ (signs : ReservoirSigns d) (u : ReservoirParameters d m) (S : Word d),
      ((R.word signs u) ++ S).eval m = g ∧
      ∀ c, R.inventory c + S.literalInventory c ≤ q m := by
  sorry

/-- Theorem 2. A reservoir satisfying Equation (9) gives diameter d*q. -/
theorem theorem2 (R : Reservoir d m) (_hd : 2 ≤ d) (_hm : 0 < m)
    (_h : R.MeetsDiameterCriterion) :
    diameter d m = (d * q m : ℕ) := by
  sorry

theorem diameter_rank_one (_hm : 0 < m) : diameter 1 m = (q m : ℕ) := by
  sorry

/-- Corollary 4. Size three means two colors. -/
theorem corollary4 (_hm : 12 ≤ m) : diameter 2 m = (2 * q m : ℕ) := by
  sorry

/-- The feasibility check at the beginning of §2. -/
def InventoryFeasible (d m : ℕ) : Prop :=
  ∃ z : Allocation d, ValidAllocation (m - 1) z ∧
    ∀ c, allocationInventory (m - 1) z c +
      max (allocationMaxSignWeight (m - 1) z c) (tau m + 1) ≤ q m

theorem inventoryFeasible_iff_reservoir (_hm : 2 ≤ m) :
    InventoryFeasible d m ↔
      ∃ R : Reservoir d m, R.UsesParetoInventories ∧ R.MeetsDiameterCriterion := by
  sorry

/-- A linear formulation with a binary variable for each inventory choice. -/
def LinearInventoryFeasible (d m : ℕ) : Prop :=
  ∃ (z : Allocation d) (used : Triple d → InventoryVector → Bool),
    ValidAllocation (m - 1) z ∧
    (∀ t, ∀ v ∈ paretoInventories (m - 1), z t v ≤ if used t v then t.selectorCount else 0) ∧
    ∀ c : Fin d,
      let H := allocationInventory (m - 1) z c
      H + tau m + 1 ≤ q m ∧
      ∀ t, ∀ v ∈ paretoInventories (m - 1),
        H + t.inventory v c ≤ q m + (if used t v then 0 else t.inventory v c)

theorem inventoryFeasible_iff_linear :
    InventoryFeasible d m ↔ LinearInventoryFeasible d m := by
  sorry

theorem diameter_of_inventoryFeasible (_hd : 3 ≤ d) (_hm : 2 ≤ m)
    (_h : InventoryFeasible d m) :
    diameter d m = (d * q m : ℕ) := by
  sorry

end UnitriangularModularDiameter
