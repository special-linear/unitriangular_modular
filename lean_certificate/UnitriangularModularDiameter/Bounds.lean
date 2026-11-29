module

public import UnitriangularModularDiameter.Diameter
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

/-! # Analytic starting moduli (§2.1) and Theorem 1 -/

@[expose] public section

namespace UnitriangularModularDiameter

set_option autoImplicit false

variable {d m : ℕ}

theorem ceilSqrt_spec (N : ℕ) : ceilSqrt N = ⌈Real.sqrt (N : ℝ)⌉₊ := by
  sorry

/-- The h₂ bound from §2.1. -/
abbrev h2 (C : ℕ) : ℕ := ceilSqrt C

/-- The square pair meets the capacity bound. Pareto minimality is unnecessary here. -/
theorem balanced_binary_pair_admissible (C : ℕ) :
    binaryInventoryAdmissible C (h2 C, h2 C) := by
  sorry

theorem balanced_binary_selector (p : Adjacent d) (C : ℕ) :
    ∃ A : Fin (C + 1) → Word d,
      IsCapacitySelector m p.root A ∧ (A 0).literalInventory = p.inventory (h2 C) (h2 C) := by
  sorry

def h3Candidate (M s : ℕ) : ℕ :=
  max (2 * h2 (s - 1) + 2 * h2 (M / s)) (s + if 1 < s then 1 else 0)

/-- Equation (10) for positive M, extended by zero at capacity zero. -/
def h3 (M : ℕ) : ℕ := ((Finset.Icc 1 M).image (h3Candidate M)).min.untopD 0

theorem h3_selector (t : Triple d) (M : ℕ) (_hM : 1 ≤ M) :
    ∃ A : Fin (M + 1) → Word d,
      IsCapacitySelector m t.root A ∧ ∀ c, (A 0).literalInventory c ≤ h3 M := by
  sorry

theorem h3_pareto_inventory (M : ℕ) (_hM : 1 ≤ M) :
    ∃ v ∈ paretoInventories M, ∀ k : Fin 3, v k ≤ h3 M := by
  sorry

theorem exists_bounded_reservoir (_hm : 2 ≤ m) :
    ∃ R : Reservoir d m, R.UsesParetoInventories ∧
      ∀ (r : Roots d 3) (k : Fin 3), R.selectorInventory r k ≤ h3 (m - 1) := by
  sorry

def selectorColorCount (c : Fin d) : ℕ :=
  ∑ t : Triple d, if c ∈ t.colors then t.selectorCount else 0

theorem selectorColorCount_formula (c : Fin d) :
    selectorColorCount c =
      ∑ i ∈ Finset.Icc (max 1 (c.val + 1 - 2)) (min (c.val + 1) (d - 2)), (d - i - 1) := by
  sorry

theorem selectorColorCount_first_three (hd : 4 ≤ d) :
    selectorColorCount (⟨0, by omega⟩ : Fin d) = d - 2 ∧
    selectorColorCount (⟨1, by omega⟩ : Fin d) = 2 * d - 5 ∧
    selectorColorCount (⟨2, by omega⟩ : Fin d) = 3 * d - 9 := by
  sorry

theorem selectorColorCount_fourth (hd : 4 ≤ d) :
    selectorColorCount (⟨3, by omega⟩ : Fin d) = if d = 4 then 1 else 3 * d - 12 := by
  sorry

theorem selectorColorCount_later (_hd : 5 ≤ d) (c : Fin d) (_hc : 3 ≤ c.val) :
    selectorColorCount c ≤ 3 * d - 12 := by
  sorry

theorem reservoir_inventory_bound_at_color (R : Reservoir d m) (h : ℕ)
    (_h : ∀ (r : Roots d 3) (k : Fin 3), R.selectorInventory r k ≤ h) (c : Fin d) :
    R.inventory c ≤ connectorInventory c + h * selectorColorCount c := by
  sorry

/-- Equation (11). The same coefficients act on natural and real bounds. -/
def inventoryBound {α : Type*} [Semiring α] [LinearOrder α] (d : ℕ) (h : α) : α :=
  if d = 3 then h
  else max (((3 * d - 9 : ℕ) : α) * h) (((3 * d - 12 : ℕ) : α) * h + ((d - 3 : ℕ) : α))

theorem reservoir_inventory_bounds (R : Reservoir d m) (_hd : 3 ≤ d) (h : ℕ) (_hh : 1 ≤ h)
    (_h : ∀ (r : Roots d 3) (k : Fin 3), R.selectorInventory r k ≤ h) :
    ∀ c, R.inventory c ≤ inventoryBound d h ∧ R.maxSignWeight c ≤ h := by
  sorry

/-- The hypothesis of Corollary 5, written with addition in ℕ. -/
def Corollary5Criterion (d m : ℕ) : Prop :=
  let h := h3 (m - 1)
  inventoryBound d h + max h (tau m + 1) ≤ q m

theorem inventoryFeasible_of_corollary5Criterion (_hd : 3 ≤ d) (_hm : 2 ≤ m)
    (_h : Corollary5Criterion d m) : InventoryFeasible d m := by
  sorry

/-- Corollary 5. A single height-three inventory bound suffices. -/
theorem corollary5 (_hd : 3 ≤ d) (_hm : 2 ≤ m) (_h : Corollary5Criterion d m) :
    diameter d m = (d * q m : ℕ) := by
  sorry

noncomputable def analyticF (M : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) +
    (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * M ^ (1 / 6 : ℝ) + 6

noncomputable def analyticP (M : ℝ) : ℝ := Real.sqrt (2 * M) + 2

/-- Equation (12). -/
theorem sqrt_add_upper (a b : ℝ) (_ha : 0 < a) (_hb : 0 ≤ b) :
    2 * Real.sqrt (a + b) ≤ 2 * Real.sqrt a + b / Real.sqrt a := by
  sorry

/-- Equation (13). -/
theorem inv_sqrt_quadratic_upper (v : ℝ) (_hv : 0 ≤ v) :
    (1 + v) ^ (-(1 / 2) : ℝ) ≤ 1 - v / 2 + 3 * v ^ (2 : ℕ) / 8 := by
  sorry

/-- Lemma 9. The finite inventory bound is controlled by F(M). -/
theorem lemma9 (M : ℕ) (_hM : 8 ≤ M) : (h3 M : ℝ) ≤ analyticF M := by
  sorry

theorem tau_le_analyticP (_hm : 1 ≤ m) : (tau m : ℝ) + 1 ≤ analyticP (↑(m - 1) : ℝ) := by
  sorry

theorem power_ratio_antitone (a : ℝ) (_ha : a ∈ Set.Icc 0 (1 / 2)) :
    AntitoneOn (fun x : ℝ => (x - 1) ^ a / x) (Set.Ici 2) := by
  sorry

/-- Equation (14), with real division by 2. -/
def AnalyticCriterion (d m : ℕ) : Prop :=
  let M : ℝ := ((m - 1 : ℕ) : ℝ)
  inventoryBound d (analyticF M) + max (analyticF M) (analyticP M) ≤ (m : ℝ) / 2 - 1

/-- Lemma 10. The hypothesis at m₀ gives the Corollary 5 criterion at every larger modulus. -/
theorem lemma10 (m₀ : ℕ) (_hd : 3 ≤ d) (_hm₀ : 9 ≤ m₀) (_h : AnalyticCriterion d m₀) :
    ∀ m : ℕ, m₀ ≤ m → Corollary5Criterion d m := by
  sorry

noncomputable def analyticThreshold (d : ℕ) : ℕ :=
  ⌈48 * (d : ℝ) ^ (3 / 2 : ℝ)⌉₊

/-- Lemma 11. The analytic threshold satisfies (14) and works for all larger moduli. -/
theorem lemma11 (_hd : 3 ≤ d) (_hm : analyticThreshold d ≤ m) :
    AnalyticCriterion d (analyticThreshold d) ∧ diameter d m = (d * q m : ℕ) := by
  sorry

/-- The least starting modulus for which the §2 allocation check keeps succeeding. -/
noncomputable def bestFeasibleThreshold (d : ℕ) : ℕ :=
  sInf {m₀ : ℕ | 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → InventoryFeasible d m}

/-- Remark 4. The asymptotic estimate concerns the allocation procedure. -/
theorem remark4 :
    Asymptotics.IsBigO Filter.atTop
      (fun d : ℕ =>
        (bestFeasibleThreshold d : ℝ) -
          (12 * Real.sqrt 6 * (d : ℝ) ^ (3 / 2 : ℝ) +
            12 * (24 : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ)))
      (fun d : ℕ => (d : ℝ)) := by
  sorry

/-- The prime-modulus order of growth recalled in the abstract. -/
theorem abstract_prime_diameter_bound :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
      ∀ (d p : ℕ), 1 ≤ d → Nat.Prime p →
        let scale := (d : ℝ) * p + (d : ℝ) ^ (2 : ℕ) * Real.log p
        lower * scale ≤ ((cayleyGraph d p).diam : ℝ) ∧
          ((cayleyGraph d p).diam : ℝ) ≤ upper * scale := by
  sorry

/-- Theorem 1. For each matrix size n ≥ 2, the diameter is (n - 1)⌊m/2⌋ eventually. -/
theorem theorem1 (n : ℕ) (_hn : 2 ≤ n) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → diameter (n - 1) m = ((n - 1) * q m : ℕ) := by
  sorry

end UnitriangularModularDiameter
