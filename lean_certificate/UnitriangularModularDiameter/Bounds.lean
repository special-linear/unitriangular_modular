module

public import UnitriangularModularDiameter.Diameter
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Analytic starting moduli (§2.1) and Theorem 1 -/

@[expose] public section

namespace UnitriangularModularDiameter

open Filter
open scoped Topology

set_option autoImplicit false

variable {d m : ℕ}

theorem ceilSqrt_spec (N : ℕ) : ceilSqrt N = ⌈Real.sqrt (N : ℝ)⌉₊ := by
  have hle (k : ℕ) : ceilSqrt N ≤ k ↔ ⌈Real.sqrt (N : ℝ)⌉₊ ≤ k := by
    rw [ceilSqrt_le_iff, Nat.ceil_le, Real.sqrt_le_left (show 0 ≤ (k : ℝ) by positivity),
      pow_two]
    norm_cast
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- The h₂ bound from §2.1. -/
abbrev h2 (C : ℕ) : ℕ := ceilSqrt C

/-- The square pair meets the capacity bound. Pareto minimality is unnecessary here. -/
theorem balanced_binary_pair_admissible (C : ℕ) :
    binaryInventoryAdmissible C (h2 C, h2 C) := by
  by_cases hC : C = 0
  · subst C
    simp [binaryInventoryAdmissible, h2, ceilSqrt]
  · have hcap : C ≤ h2 C * h2 C := (ceilSqrt_le_iff C (h2 C)).mp le_rfl
    have hpos : 0 < h2 C := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h, hC] at hcap
    simpa only [binaryInventoryAdmissible, ite_eq_right hC] using And.intro hpos (And.intro hpos hcap)

/-- Minimize the coordinate sum among candidates dominated by the given candidate. -/
private theorem exists_pareto_le {α : Type*} [PartialOrder α]
    [DecidableRel (fun a b : α => a ≤ b)] (s : Finset α) (score : α → ℕ)
    (hscore : StrictMono score) {v : α} (hv : v ∈ s) :
    ∃ w ∈ paretoFrontier s, w ≤ v := by
  let bounded := s.filter (fun w => w ≤ v)
  have hnonempty : bounded.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩⟩
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image bounded score hnonempty
  obtain ⟨hws, hwv⟩ := Finset.mem_filter.mp hw
  refine ⟨w, Finset.mem_filter.mpr ⟨hws, ?_⟩, hwv⟩
  intro z hz hzw
  by_contra hwz
  have hzb : z ∈ bounded := Finset.mem_filter.mpr ⟨hz, hzw.trans hwv⟩
  exact (not_lt_of_ge (hmin z hzb)) (hscore (lt_of_le_not_ge hzw hwz))

/-- The bounded minimal pair in the revised §2.1 argument. -/
theorem exists_binaryInventory_le_h2 (C : ℕ) :
    ∃ p ∈ binaryInventories C, p.1 ≤ h2 C ∧ p.2 ≤ h2 C := by
  by_cases hC : C = 0
  · subst C
    exact ⟨(0, 0), by simp [binaryInventories], Nat.zero_le _, Nat.zero_le _⟩
  · let candidates := ((Finset.Icc 1 C).product (Finset.Icc 1 C)).filter
        fun p => C ≤ p.1 * p.2
    have hbox : h2 C ≤ C := (ceilSqrt_le_iff C C).mpr
      (Nat.le_mul_of_pos_right C (Nat.pos_of_ne_zero hC))
    obtain ⟨hfirst, hsecond, hcap⟩ : 0 < h2 C ∧ 0 < h2 C ∧ C ≤ h2 C * h2 C := by
      simpa only [binaryInventoryAdmissible, ite_eq_right hC] using balanced_binary_pair_admissible C
    have hsquare : (h2 C, h2 C) ∈ candidates := by
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hfirst, hbox⟩,
          Finset.mem_Icc.mpr ⟨hsecond, hbox⟩⟩, hcap⟩
    have hscore : StrictMono (fun p : ℕ × ℕ => p.1 + p.2) := by
      intro x y hxy
      obtain ⟨hfirst, hsecond⟩ := (Prod.le_def.mp hxy.le)
      by_contra! hsum
      exact (ne_of_lt hxy) (Prod.ext (by omega) (by omega))
    obtain ⟨p, hp, hdom⟩ := exists_pareto_le candidates _ hscore hsquare
    exact ⟨p, by simpa only [binaryInventories, ite_eq_right hC, candidates] using hp, hdom.1, hdom.2⟩

theorem balanced_binary_selector (p : Adjacent d) (C : ℕ) :
    ∃ A : Fin (C + 1) → Word d,
      IsCapacitySelector m p.root A ∧ (A 0).literalInventory = p.inventory (h2 C) (h2 C) := by
  exact binarySelector_of_admissible p C (h2 C, h2 C) (balanced_binary_pair_admissible C)

def h3Candidate (M s : ℕ) : ℕ :=
  max (2 * h2 (s - 1) + 2 * h2 (M / s)) (s + if 1 < s then 1 else 0)

/-- Equation (10) for positive M, extended by zero at capacity zero. -/
def h3 (M : ℕ) : ℕ := ((Finset.Icc 1 M).image (h3Candidate M)).min.untopD 0

private theorem h3_attains (M : ℕ) (hM : 1 ≤ M) :
    ∃ s ∈ Finset.Icc 1 M, h3Candidate M s = h3 M := by
  let values := (Finset.Icc 1 M).image (h3Candidate M)
  have hnonempty : values.Nonempty := (Finset.nonempty_Icc.mpr hM).image _
  have hmem : h3 M ∈ values := by
    change values.min.untopD 0 ∈ values
    rw [← Finset.coe_min' hnonempty]
    exact Finset.min'_mem values hnonempty
  exact Finset.mem_image.mp hmem

private theorem h3_le_candidate {M s : ℕ} (hs : s ∈ Finset.Icc 1 M) :
    h3 M ≤ h3Candidate M s := by
  let values := (Finset.Icc 1 M).image (h3Candidate M)
  have hmem : h3Candidate M s ∈ values := Finset.mem_image_of_mem _ hs
  have hnonempty : values.Nonempty := ⟨_, hmem⟩
  change values.min.untopD 0 ≤ h3Candidate M s
  rw [← Finset.coe_min' hnonempty]
  exact Finset.min'_le values _ hmem

theorem h3_pareto_inventory (M : ℕ) (_hM : 1 ≤ M) :
    ∃ v ∈ paretoInventories M, ∀ k : Fin 3, v k ≤ h3 M := by
  obtain ⟨s, hs, hsval⟩ := h3_attains M _hM
  obtain ⟨ab, hab, ha, hb⟩ := exists_binaryInventory_le_h2 (M / s)
  obtain ⟨pr, hpr, hp, hr⟩ := exists_binaryInventory_le_h2 (s - 1)
  let v := combinedInventory s ab pr LiftDirection.right LiftDirection.right
  have hv : v ∈ candidateInventories M := by
    unfold candidateInventories
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr
      ⟨ab, hab, Finset.mem_biUnion.mpr ⟨pr, hpr, Finset.mem_insert_self _ _⟩⟩⟩
  have hbound (k : Fin 3) : v k ≤ h3 M := by
    rw [← hsval]
    fin_cases k
    · apply le_trans ?_ (le_max_left _ _)
      change 2 * (ab.1 + pr.1) ≤ 2 * h2 (s - 1) + 2 * h2 (M / s)
      omega
    · apply le_trans ?_ (le_max_left _ _)
      change 2 * (ab.2 + pr.2) ≤ 2 * h2 (s - 1) + 2 * h2 (M / s)
      omega
    · exact le_max_right _ _
  have hscore : StrictMono (fun w : InventoryVector => ∑ k : Fin 3, w k) := by
    intro x y hxy
    apply Finset.sum_lt_sum (fun k _ => hxy.le k)
    by_contra! h
    exact (ne_of_lt hxy) (funext fun k => le_antisymm (hxy.le k) (h k (Finset.mem_univ k)))
  obtain ⟨w, hw, hwv⟩ := exists_pareto_le (candidateInventories M) _ hscore hv
  exact ⟨w, hw, fun k => (hwv k).trans (hbound k)⟩

private theorem triple_inventory_le (t : Triple d) (v : InventoryVector) (h : ℕ)
    (hv : ∀ k, v k ≤ h) (c : Fin d) :
    t.inventory v c ≤ if c ∈ t.colors then h else 0 := by
  have hinjective : Function.Injective t.color := by
    intro i j hij
    have hval := congrArg Fin.val hij
    change t.val.val + i.val = t.val.val + j.val at hval
    exact Fin.ext (Nat.add_left_cancel hval)
  by_cases hc : c ∈ t.colors
  · obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hc
    rw [ite_eq_left hc, ← heq]
    simpa [Triple.inventory, hinjective.eq_iff] using hv k
  · have hne (k : Fin 3) : t.color k ≠ c := fun heq =>
      hc (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, heq⟩)
    simp [Triple.inventory, hne, hc]

theorem h3_selector (t : Triple d) (M : ℕ) (_hM : 1 ≤ M) :
    ∃ A : Fin (M + 1) → Word d,
      IsCapacitySelector m t.root A ∧ ∀ c, (A 0).literalInventory c ≤ h3 M := by
  obtain ⟨v, hv, hbound⟩ := h3_pareto_inventory M _hM
  obtain ⟨A, hA, hinventory⟩ := paretoInventory_selector (m := m) t M v hv
  refine ⟨A, hA, fun c => ?_⟩
  rw [hinventory]
  exact (triple_inventory_le t v _ hbound c).trans (by split <;> omega)

private def singleInventoryAllocation (w : InventoryVector) : Allocation d :=
  fun t v => if v = w then t.selectorCount else 0

private theorem singleInventoryAllocation_valid {M : ℕ} {w : InventoryVector}
    (hw : w ∈ paretoInventories M) : ValidAllocation M (singleInventoryAllocation (d := d) w) := by
  constructor
  · intro t v hv
    have hne : v ≠ w := by
      intro heq
      exact hv (heq.symm ▸ hw)
    simp [singleInventoryAllocation, hne]
  · intro t
    unfold singleInventoryAllocation
    rw [Finset.sum_ite_eq', ite_eq_left hw]

theorem exists_bounded_reservoir (_hm : 2 ≤ m) :
    ∃ R : Reservoir d m, R.UsesParetoInventories ∧
      ∀ (r : Roots d 3) (k : Fin 3), R.selectorInventory r k ≤ h3 (m - 1) := by
  obtain ⟨w, hw, hbound⟩ := h3_pareto_inventory (m - 1) (by omega)
  let z : Allocation d := singleInventoryAllocation w
  obtain ⟨R, hR, halloc⟩ := reservoir_of_allocation _hm z (singleInventoryAllocation_valid hw)
  refine ⟨R, hR, fun r k => ?_⟩
  have hpos : 0 < R.allocation r.triple (R.selectorInventory r) := by
    unfold Reservoir.allocation
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have heq : R.selectorInventory r = w := by
    by_contra h
    rw [halloc] at hpos
    simp [z, singleInventoryAllocation, h] at hpos
  rw [heq]
  exact hbound k

def selectorColorCount (c : Fin d) : ℕ :=
  ∑ t : Triple d, if c ∈ t.colors then t.selectorCount else 0

private theorem mem_triple_colors_iff (t : Triple d) (c : Fin d) :
    c ∈ t.colors ↔ t.val.val ≤ c.val ∧ c.val ≤ t.val.val + 2 := by
  rw [Triple.colors, Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    have hk := k.isLt
    change t.val.val ≤ t.val.val + k.val ∧ t.val.val + k.val ≤ t.val.val + 2
    omega
  · rintro ⟨hfirst, hlast⟩
    refine ⟨⟨c.val - t.val.val, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change t.val.val + (c.val - t.val.val) = c.val
    omega

theorem selectorColorCount_formula (c : Fin d) :
    selectorColorCount c =
      ∑ i ∈ Finset.Icc (max 1 (c.val + 1 - 2)) (min (c.val + 1) (d - 2)), (d - i - 1) := by
  rw [selectorColorCount, ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => t.val.val + 1) ?_ ?_ ?_ ?_
  · intro t ht
    have hc := (mem_triple_colors_iff t c).mp (Finset.mem_filter.mp ht).2
    have htriple := t.property
    apply Finset.mem_Icc.mpr
    omega
  · intro t _ t' _ h
    apply Subtype.ext
    apply Fin.ext
    omega
  · intro i hi
    have hends := Finset.mem_Icc.mp hi
    have hrow : i - 1 < d := by omega
    have htriple : i - 1 + 2 < d := by omega
    let t : Triple d := ⟨⟨i - 1, hrow⟩, htriple⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_triple_colors_iff t c).mpr ?_⟩, ?_⟩
    · change i - 1 ≤ c.val ∧ c.val ≤ i - 1 + 2
      omega
    · change i - 1 + 1 = i
      omega
  · intro t _
    change (d - t.val.val - 2 : ℕ) = d - (t.val.val + 1) - 1
    omega

theorem selectorColorCount_first_three (hd : 4 ≤ d) :
    selectorColorCount (⟨0, by omega⟩ : Fin d) = d - 2 ∧
    selectorColorCount (⟨1, by omega⟩ : Fin d) = 2 * d - 5 ∧
    selectorColorCount (⟨2, by omega⟩ : Fin d) = 3 * d - 9 := by
  have hIcc₂ : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hIcc₃ : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [selectorColorCount_formula]
    change (∑ i ∈ Finset.Icc 1 (min 1 (d - 2)), (d - i - 1)) = d - 2
    rw [min_eq_left (show 1 ≤ d - 2 by omega), Finset.Icc_self, Finset.sum_singleton]
    omega
  · rw [selectorColorCount_formula]
    change (∑ i ∈ Finset.Icc 1 (min 2 (d - 2)), (d - i - 1)) = 2 * d - 5
    rw [min_eq_left (show 2 ≤ d - 2 by omega), hIcc₂]
    rw [Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    omega
  · by_cases hd4 : d = 4
    · subst d
      change selectorColorCount (⟨2, by decide⟩ : Fin 4) = 3 * 4 - 9
      decide
    · rw [selectorColorCount_formula]
      change (∑ i ∈ Finset.Icc 1 (min 3 (d - 2)), (d - i - 1)) = 3 * d - 9
      rw [min_eq_left (show 3 ≤ d - 2 by omega), hIcc₃]
      rw [Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
      omega

theorem selectorColorCount_fourth (hd : 4 ≤ d) :
    selectorColorCount (⟨3, by omega⟩ : Fin d) = if d = 4 then 1 else 3 * d - 12 := by
  by_cases hd4 : d = 4
  · subst d
    change selectorColorCount (⟨3, by decide⟩ : Fin 4) = if 4 = 4 then 1 else 3 * 4 - 12
    decide
  by_cases hd5 : d = 5
  · subst d
    change selectorColorCount (⟨3, by decide⟩ : Fin 5) = if 5 = 4 then 1 else 3 * 5 - 12
    decide
  rw [selectorColorCount_formula, ite_eq_right hd4]
  change (∑ i ∈ Finset.Icc 2 (min 4 (d - 2)), (d - i - 1)) = 3 * d - 12
  have hIcc : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  rw [min_eq_left (show 4 ≤ d - 2 by omega), hIcc]
  rw [Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : 3 ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
  omega

theorem selectorColorCount_later (_hd : 5 ≤ d) (c : Fin d) (_hc : 3 ≤ c.val) :
    selectorColorCount c ≤ 3 * d - 12 := by
  rw [selectorColorCount_formula]
  have hlow : max 1 (c.val + 1 - 2) = c.val - 1 := by omega
  rw [hlow]
  have hIcc : Finset.Icc (c.val - 1) (c.val + 1) = {c.val - 1, c.val, c.val + 1} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h₁ : c.val - 1 ∉ ({c.val, c.val + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h₂ : c.val ∉ ({c.val + 1} : Finset ℕ) := by simp
  calc
    _ ≤ ∑ i ∈ Finset.Icc (c.val - 1) (c.val + 1), (d - i - 1) :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (min_le_left _ _))
    _ ≤ 3 * d - 12 := by
      rw [hIcc, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
      omega

private theorem selector_literalInventory_le (R : Reservoir d m) (h : ℕ)
    (hh : ∀ (r : Roots d 3) (k : Fin 3), R.selectorInventory r k ≤ h)
    (r : Roots d 3) (c : Fin d) :
    (R.family r 0).literalInventory c ≤ if c ∈ r.triple.colors then h else 0 := by
  by_cases hc : c ∈ r.triple.colors
  · rw [ite_eq_left hc]
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact hh r k
  · rw [ite_eq_right hc, reservoir_selector_literalInventory, Triple.inventory_eq_zero_outside _ _ hc]

theorem reservoir_inventory_bound_at_color (R : Reservoir d m) (h : ℕ)
    (_h : ∀ (r : Roots d 3) (k : Fin 3), R.selectorInventory r k ≤ h) (c : Fin d) :
    R.inventory c ≤ connectorInventory c + h * selectorColorCount c := by
  rw [reservoir_inventory_formula]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ r : Roots d 3, if c ∈ r.triple.colors then h else 0 :=
      Finset.sum_le_sum fun r _ => selector_literalInventory_le R h _h r c
    _ = ∑ t : Triple d, ∑ _r ∈ Finset.univ.filter (fun r : Roots d 3 => r.triple = t),
        if c ∈ t.colors then h else 0 :=
      (Finset.sum_fiberwise' Finset.univ (fun r : Roots d 3 => r.triple)
        (fun t => if c ∈ t.colors then h else 0)).symm
    _ = _ := by
      rw [selectorColorCount, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases hc : c ∈ t.colors
      · simp [hc, Triple.roots_card, Nat.mul_comm]
      · simp [hc]

/-- Equation (11). The same coefficients act on natural and real bounds. -/
def inventoryBound {α : Type*} [Semiring α] [LinearOrder α] (d : ℕ) (h : α) : α :=
  if d = 3 then h
  else max (((3 * d - 9 : ℕ) : α) * h) (((3 * d - 12 : ℕ) : α) * h + ((d - 3 : ℕ) : α))

private theorem connector_add_mul_selectorColorCount_le (hd : 3 ≤ d) (h : ℕ)
    (hh : 1 ≤ h) (c : Fin d) :
    connectorInventory c + h * selectorColorCount c ≤ inventoryBound d h := by
  by_cases hd3 : d = 3
  · subst d
    have hbase : connectorInventory c = 0 ∧ selectorColorCount c = 1 := by
      fin_cases c <;> decide
    simp [hbase.1, hbase.2, inventoryBound]
  have hd4 : 4 ≤ d := by omega
  change connectorInventory c + h * selectorColorCount c ≤
    if d = 3 then h else max ((3 * d - 9) * h) ((3 * d - 12) * h + (d - 3))
  rw [ite_eq_right hd3]
  by_cases hc : 3 ≤ c.val
  · by_cases hdeq : d = 4
    · have hval : c.val = 3 := by have := c.isLt; omega
      have hcolor : c = ⟨3, by omega⟩ := Fin.ext hval
      have hcount : selectorColorCount c = 1 := by
        rw [hcolor, selectorColorCount_fourth hd4, ite_eq_left hdeq]
      have hconnector : connectorInventory c = 1 := by
        rw [connectorInventory, ite_eq_left hc]
        omega
      rw [hcount, hconnector, mul_one]
      apply le_trans ?_ (le_max_left _ _)
      rw [hdeq]
      omega
    · have hcount := selectorColorCount_later (by omega) c hc
      have hconnector : connectorInventory c ≤ d - 3 := by
        rw [connectorInventory, ite_eq_left hc]
        omega
      calc
        _ ≤ (d - 3) + h * (3 * d - 12) :=
          Nat.add_le_add hconnector (Nat.mul_le_mul_left h hcount)
        _ = (3 * d - 12) * h + (d - 3) := by rw [add_comm, mul_comm h]
        _ ≤ _ := le_max_right _ _
  · obtain ⟨hzero, hone, htwo⟩ := selectorColorCount_first_three hd4
    have hcount : selectorColorCount c ≤ 3 * d - 9 := by
      have hcases : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [show c = (⟨0, by omega⟩ : Fin d) from Fin.ext h0, hzero]
        omega
      · rw [show c = (⟨1, by omega⟩ : Fin d) from Fin.ext h1, hone]
        omega
      · rw [show c = (⟨2, by omega⟩ : Fin d) from Fin.ext h2, htwo]
    rw [connectorInventory, ite_eq_right hc, zero_add, mul_comm h]
    exact (Nat.mul_le_mul_right h hcount).trans (le_max_left _ _)

theorem reservoir_inventory_bounds (R : Reservoir d m) (_hd : 3 ≤ d) (h : ℕ) (_hh : 1 ≤ h)
    (_h : ∀ (r : Roots d 3) (k : Fin 3), R.selectorInventory r k ≤ h) :
    ∀ c, R.inventory c ≤ inventoryBound d h ∧ R.maxSignWeight c ≤ h := by
  intro c
  refine ⟨(reservoir_inventory_bound_at_color R h _h c).trans
    (connector_add_mul_selectorColorCount_le _hd h _hh c), ?_⟩
  unfold Reservoir.maxSignWeight
  apply max_le
  · split_ifs <;> omega
  · apply Finset.sup_le_iff.mpr
    intro r _
    have hb := selector_literalInventory_le R h _h r c
    split_ifs at hb <;> omega

/-- The hypothesis of Corollary 5, written with addition in ℕ. -/
def Corollary5Criterion (d m : ℕ) : Prop :=
  let h := h3 (m - 1)
  inventoryBound d h + max h (tau m + 1) ≤ q m

theorem inventoryFeasible_of_corollary5Criterion (_hd : 3 ≤ d) (_hm : 2 ≤ m)
    (_h : Corollary5Criterion d m) : InventoryFeasible d m := by
  let M := m - 1
  let h := h3 M
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hh : 1 ≤ h := by
    obtain ⟨s, hs, hval⟩ := h3_attains M hM
    calc
      1 ≤ s := (Finset.mem_Icc.mp hs).1
      _ ≤ s + (if 1 < s then 1 else 0) := Nat.le_add_right _ _
      _ ≤ h3Candidate M s := le_max_right _ _
      _ = h := hval
  obtain ⟨w, hw, hwBound⟩ := h3_pareto_inventory M hM
  let z : Allocation d := singleInventoryAllocation w
  refine ⟨z, singleInventoryAllocation_valid hw, ?_⟩
  intro c
  have hinventory : allocationInventory M z c ≤ connectorInventory c + h * selectorColorCount c := by
    unfold allocationInventory selectorColorCount
    rw [Finset.mul_sum]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro t _
    have hsum : (∑ v ∈ paretoInventories M, z t v * t.inventory v c) =
        t.selectorCount * t.inventory w c := by
      simp only [z, singleInventoryAllocation, ite_mul, zero_mul,
        Finset.sum_ite_eq', ite_eq_left hw]
    rw [hsum]
    calc
      _ ≤ t.selectorCount * (if c ∈ t.colors then h else 0) :=
        Nat.mul_le_mul_left _ (triple_inventory_le t w h hwBound c)
      _ = _ := by split <;> simp [mul_comm]
  have hweight : allocationMaxSignWeight M z c ≤ h := by
    unfold allocationMaxSignWeight
    apply max_le
    · split <;> omega
    · apply Finset.sup_le
      intro t _
      apply Finset.sup_le
      intro v _
      by_cases heq : v = w
      · subst v
        split
        · exact (triple_inventory_le t w h hwBound c).trans (by split <;> omega)
        · exact Nat.zero_le _
      · simp [z, singleInventoryAllocation, heq]
  have htotal := hinventory.trans (connector_add_mul_selectorColorCount_le _hd h hh c)
  exact (Nat.add_le_add htotal (max_le_max hweight le_rfl)).trans _h

/-- Corollary 5. A single height-three inventory bound suffices. -/
theorem corollary5 (_hd : 3 ≤ d) (_hm : 2 ≤ m) (_h : Corollary5Criterion d m) :
    diameter d m = (d * q m : ℕ) := by
  exact diameter_of_inventoryFeasible _hd _hm (inventoryFeasible_of_corollary5Criterion _hd _hm _h)

noncomputable def analyticF (M : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) +
    (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * M ^ (1 / 6 : ℝ) + 6

noncomputable def analyticP (M : ℝ) : ℝ := Real.sqrt (2 * M) + 2

/-- Equation (12). -/
theorem sqrt_add_upper (a b : ℝ) (_ha : 0 < a) (_hb : 0 ≤ b) :
    2 * Real.sqrt (a + b) ≤ 2 * Real.sqrt a + b / Real.sqrt a := by
  have ha : 0 ≤ a := _ha.le
  have hab : 0 ≤ a + b := add_nonneg ha _hb
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr _ha
  have hmul : (2 * Real.sqrt (a + b) - 2 * Real.sqrt a) * Real.sqrt a ≤ b := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hab, sq_nonneg (Real.sqrt (a + b) - Real.sqrt a)]
  linarith [(le_div_iff₀ hs).mpr hmul]

/-- Equation (13). -/
theorem inv_sqrt_quadratic_upper (v : ℝ) (_hv : 0 ≤ v) :
    (1 + v) ^ (-(1 / 2) : ℝ) ≤ 1 - v / 2 + 3 * v ^ (2 : ℕ) / 8 := by
  let p : ℝ := 1 - v / 2 + 3 * v ^ (2 : ℕ) / 8
  have hp : 0 ≤ p := by
    dsimp [p]
    nlinarith [sq_nonneg (v - (2 / 3 : ℝ))]
  have hv : 0 < 1 + v := by linarith
  have hs : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.mpr hv
  have hsq : 1 ≤ (1 + v) * p ^ 2 := by
    calc
      1 ≤ 1 + v ^ 3 * (9 * (v - (5 / 6 : ℝ)) ^ 2 + 135 / 4) / 64 :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [p]; ring
  have hmul : 1 ≤ p * Real.sqrt (1 + v) := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg hp hs.le)).mp
    rw [mul_pow, Real.sq_sqrt hv.le]
    simpa only [one_pow, mul_comm] using hsq
  change (1 + v) ^ (-(1 / 2) : ℝ) ≤ p
  rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, ← one_div]
  exact (div_le_iff₀ hs).mpr hmul

private theorem sqrt_balance_upper (x : ℝ) (hx : 0 < x) :
    let u := x ^ 2 + (4 / 3 : ℝ) * x
    2 * Real.sqrt u + x ^ 3 / Real.sqrt u ≤ u + 2 := by
  let u := x ^ 2 + (4 / 3 : ℝ) * x
  change 2 * Real.sqrt u + x ^ 3 / Real.sqrt u ≤ u + 2
  have hfirst := sqrt_add_upper (x ^ 2) ((4 / 3 : ℝ) * x) (by positivity) (by positivity)
  have hquot : (4 / 3 : ℝ) * x / x = 4 / 3 := by field_simp
  rw [Real.sqrt_sq hx.le, hquot] at hfirst
  let v : ℝ := (4 / 3 : ℝ) / x
  have hv : 0 ≤ v := by positivity
  have hxv : x * v = 4 / 3 := by dsimp [v]; field_simp
  have hfactor : u = x ^ 2 * (1 + v) := by
    calc
      u = x ^ 2 + (x * v) * x := by rw [hxv]
      _ = _ := by ring
  have hroot : Real.sqrt u = x * Real.sqrt (1 + v) := by
    rw [hfactor, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hleft : x ^ 3 / Real.sqrt u = x ^ 2 * (1 + v) ^ (-(1 / 2) : ℝ) := by
    have hpos : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.mpr (by linarith)
    rw [hroot, Real.rpow_neg (by linarith : 0 ≤ 1 + v), ← Real.sqrt_eq_rpow]
    field_simp
  have hright : x ^ 2 * (1 - v / 2 + 3 * v ^ 2 / 8) =
      x ^ 2 - (2 / 3 : ℝ) * x + 2 / 3 := by
    calc
      _ = x ^ 2 - (x * v) * x / 2 + 3 * (x * v) ^ 2 / 8 := by ring
      _ = _ := by rw [hxv]; ring
  have hsecond := mul_le_mul_of_nonneg_left (inv_sqrt_quadratic_upper v hv) (sq_nonneg x)
  rw [← hleft, hright] at hsecond
  dsimp [u]
  linarith

private theorem cast_ceilSqrt_lt (N : ℕ) :
    (ceilSqrt N : ℝ) < Real.sqrt (N : ℝ) + 1 := by
  rw [ceilSqrt_spec]
  exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)

/-- Lemma 9. The finite inventory bound is controlled by F(M). -/
theorem lemma9 (M : ℕ) (_hM : 8 ≤ M) : (h3 M : ℝ) ≤ analyticF M := by
  let r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let t : ℝ := (M : ℝ) ^ (1 / 6 : ℝ)
  let x := r * t
  let u := x ^ 2 + (4 / 3 : ℝ) * x
  let s := ⌈u⌉₊
  have hMReal : (8 : ℝ) ≤ M := by exact_mod_cast _hM
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have ht : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have hx : 0 < x := mul_pos hr ht
  have hu : 0 < u := by dsimp [u]; positivity
  have hrCube : r ^ 3 = 2 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have htSix : t ^ 6 = M := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
    norm_num
  have hrSq : r ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num
  have htSq : t ^ 2 = (M : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
    congr 1
    norm_num
  have hF : analyticF M = u + 6 := by
    unfold analyticF
    rw [← hrSq, ← htSq]
    dsimp [u, x]
    ring
  have hxCube : x ^ 3 = 2 * t ^ 3 := by
    dsimp [x]
    rw [mul_pow, hrCube]
  have hrOne : 1 ≤ r := by
    apply (pow_le_pow_iff_left₀ zero_le_one hr.le (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hrCube]
    norm_num
  have hrSqLe : r ^ 2 ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hrOne (sq_nonneg r), hrCube]
  have hrUpper : r ≤ 3 / 2 := by
    apply (pow_le_pow_iff_left₀ hr.le (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hrCube]
    norm_num
  have hmu : (4 / 3 : ℝ) * r ≤ 2 := by linarith
  have htSqLower : 2 ≤ t ^ 2 := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (sq_nonneg t) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← pow_mul, show 2 * 3 = (6 : ℕ) by decide, htSix]
    norm_num
    exact _hM
  have htOne : 1 ≤ t := by
    apply (sq_le_sq₀ zero_le_one ht.le).mp
    nlinarith
  have htFourth : 4 ≤ t ^ 4 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htSqLower 2 using 1 <;> ring
  have huLe : u ≤ M := calc
    u = r ^ 2 * t ^ 2 + ((4 / 3 : ℝ) * r) * t := by dsimp [u, x]; ring
    _ ≤ 2 * t ^ 2 + 2 * t :=
      add_le_add (mul_le_mul_of_nonneg_right hrSqLe (sq_nonneg t))
        (mul_le_mul_of_nonneg_right hmu ht.le)
    _ ≤ 4 * t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right htOne ht.le]
    _ ≤ t ^ 6 := by
      calc
        4 * t ^ 2 ≤ t ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right htFourth (sq_nonneg t)
        _ = _ := by ring
    _ = M := htSix
  have hsLo : u ≤ (s : ℝ) := Nat.le_ceil _
  have hsHi : (s : ℝ) < u + 1 := Nat.ceil_lt_add_one hu.le
  have hsPos : 0 < (s : ℝ) := hu.trans_le hsLo
  have hsOne : 1 ≤ s := Nat.succ_le_of_lt (by exact_mod_cast hsPos)
  have hsM : s ≤ M := Nat.ceil_le.mpr huLe
  have hsub : ((s - 1 : ℕ) : ℝ) ≤ u := by
    rw [Nat.cast_sub hsOne, Nat.cast_one]
    linarith
  have hq : ((M / s : ℕ) : ℝ) ≤ (M : ℝ) / u := calc
    _ ≤ (M : ℝ) / (s : ℝ) := (le_div_iff₀ hsPos).mpr (by exact_mod_cast Nat.div_mul_le_self M s)
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg M) hu hsLo
  have hsqrtQuot : Real.sqrt ((M : ℝ) / u) = t ^ 3 / Real.sqrt u := by
    rw [Real.sqrt_div (Nat.cast_nonneg M), ← htSix, show t ^ 6 = (t ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have h2Sub := (cast_ceilSqrt_lt (s - 1)).trans_le
    (add_le_add (Real.sqrt_le_sqrt hsub) (le_refl (1 : ℝ)))
  have h2Quot := (cast_ceilSqrt_lt (M / s)).trans_le
    (add_le_add (Real.sqrt_le_sqrt hq) (le_refl (1 : ℝ)))
  rw [hsqrtQuot] at h2Quot
  have hbalance := sqrt_balance_upper x hx
  change 2 * Real.sqrt u + x ^ 3 / Real.sqrt u ≤ u + 2 at hbalance
  rw [hxCube, mul_div_assoc] at hbalance
  have hfirst : ((2 * h2 (s - 1) + 2 * h2 (M / s) : ℕ) : ℝ) ≤ u + 6 := by
    simp only [h2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h2Sub, h2Quot, hbalance]
  have hsecond : ((s + (if 1 < s then 1 else 0) : ℕ) : ℝ) ≤ u + 6 := by
    rw [Nat.cast_add]
    have hindicator : (((if 1 < s then 1 else 0) : ℕ) : ℝ) ≤ 1 := by split <;> norm_num
    linarith only [hsHi, hindicator]
  rw [hF]
  have hmin : (h3 M : ℝ) ≤ h3Candidate M s := by
    exact_mod_cast h3_le_candidate (Finset.mem_Icc.mpr ⟨hsOne, hsM⟩)
  refine hmin.trans ?_
  unfold h3Candidate
  rw [Nat.cast_max]
  exact max_le hfirst hsecond

theorem tau_le_analyticP (_hm : 1 ≤ m) : (tau m : ℝ) + 1 ≤ analyticP (↑(m - 1) : ℝ) := by
  have htau := cast_ceilSqrt_lt (2 * (m - 1))
  rw [Nat.cast_mul, Nat.cast_ofNat] at htau
  unfold tau analyticP
  linarith

theorem power_ratio_antitone (a : ℝ) (_ha : a ∈ Set.Icc 0 (1 / 2)) :
    AntitoneOn (fun x : ℝ => (x - 1) ^ a / x) (Set.Ici 2) := by
  intro x hx y _ hxy
  have hx₂ : 2 ≤ x := hx
  have hxPos : 0 < x := by linarith
  have hyPos : 0 < y := hxPos.trans_le hxy
  have hxSub : 0 < x - 1 := by linarith
  have hySub : 0 ≤ y - 1 := by linarith
  have hratio : (y - 1) / (x - 1) ≤ (y / x) ^ 2 := by
    rw [div_pow]
    apply (div_le_div_iff₀ hxSub (sq_pos_of_pos hxPos)).mpr
    have hfactor : 0 ≤ (x - 1) * y - x := by
      nlinarith [mul_nonneg (show 0 ≤ x - 2 by linarith) hyPos.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hfactor]
  have hbase : 1 ≤ y / x := (le_div_iff₀ hxPos).mpr (by simpa only [one_mul] using hxy)
  have hpower : (y - 1) ^ a / (x - 1) ^ a ≤ y / x := by
    calc
      _ = ((y - 1) / (x - 1)) ^ a := (Real.div_rpow hySub hxSub.le a).symm
      _ ≤ ((y / x) ^ 2) ^ a := Real.rpow_le_rpow (div_nonneg hySub hxSub.le) hratio _ha.1
      _ = (y / x) ^ (2 * a) := by rw [Real.rpow_mul (by positivity), Real.rpow_two]
      _ ≤ y / x := by
        have ha : a ≤ 1 / 2 := _ha.2
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hbase (show 2 * a ≤ 1 by linarith)
  exact (div_le_div_iff₀ hyPos hxPos).mpr
    (by simpa only [mul_comm y] using
      (div_le_div_iff₀ (Real.rpow_pos_of_pos hxSub a) hxPos).mp hpower)

/-- Equation (14), with real division by 2. -/
def AnalyticCriterion (d m : ℕ) : Prop :=
  let M : ℝ := ((m - 1 : ℕ) : ℝ)
  inventoryBound d (analyticF M) + max (analyticF M) (analyticP M) ≤ (m : ℝ) / 2 - 1

private theorem analyticF_ratio_antitone :
    AntitoneOn (fun x : ℝ => analyticF (x - 1) / x) (Set.Ici 2) := by
  intro x hx y hy hxy
  have hxPos : 0 < x := by linarith [show 2 ≤ x from hx]
  have hCube := power_ratio_antitone (1 / 3) (by norm_num [Set.mem_Icc]) hx hy hxy
  have hSixth := power_ratio_antitone (1 / 6) (by norm_num [Set.mem_Icc]) hx hy hxy
  simp only [analyticF, add_div, mul_div_assoc]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hCube (by positivity))
      (mul_le_mul_of_nonneg_left hSixth (by positivity)))
    (div_le_div_of_nonneg_left (by norm_num) hxPos hxy)

private theorem analyticP_ratio_antitone :
    AntitoneOn (fun x : ℝ => analyticP (x - 1) / x) (Set.Ici 2) := by
  intro x hx y hy hxy
  have hxPos : 0 < x := by linarith [show 2 ≤ x from hx]
  have hSquare := power_ratio_antitone (1 / 2) (by norm_num [Set.mem_Icc]) hx hy hxy
  simp only [analyticP, Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_eq_rpow, add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hSquare (by positivity))
    (div_le_div_of_nonneg_left (by norm_num) hxPos hxy)

private theorem inventoryBound_mono_real (d : ℕ) : Monotone (inventoryBound d : ℝ → ℝ) := by
  intro x y hxy
  unfold inventoryBound
  split
  · exact hxy
  · exact max_le_max (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _))
      (add_le_add (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)) le_rfl)

private theorem cast_inventoryBound (d h : ℕ) :
    ((inventoryBound d h : ℕ) : ℝ) = inventoryBound d (h : ℝ) := by
  unfold inventoryBound
  split
  · rfl
  · simp only [Nat.cast_max, Nat.cast_add, Nat.cast_mul, Nat.cast_id]

/-- Lemma 10. The hypothesis at m₀ gives the Corollary 5 criterion at every larger modulus. -/
theorem lemma10 (m₀ : ℕ) (_hd : 3 ≤ d) (_hm₀ : 9 ≤ m₀) (_h : AnalyticCriterion d m₀) :
    ∀ m : ℕ, m₀ ≤ m → Corollary5Criterion d m := by
  let A (x : ℝ) :=
    inventoryBound d (analyticF (x - 1)) + max (analyticF (x - 1)) (analyticP (x - 1))
  have hARatio : AntitoneOn (fun x : ℝ => A x / x) (Set.Ici 2) := by
    intro x hx y hy hxy
    have hxPos : 0 < x := by linarith [show 2 ≤ x from hx]
    have hyPos : 0 < y := hxPos.trans_le hxy
    have hF := analyticF_ratio_antitone hx hy hxy
    have hP := analyticP_ratio_antitone hx hy hxy
    change analyticF (y - 1) / y ≤ analyticF (x - 1) / x at hF
    change analyticP (y - 1) / y ≤ analyticP (x - 1) / x at hP
    have hK : inventoryBound d (analyticF (y - 1)) / y ≤
        inventoryBound d (analyticF (x - 1)) / x := by
      unfold inventoryBound
      split
      · exact hF
      · rw [← max_div_div_right hyPos.le, ← max_div_div_right hxPos.le]
        simp only [add_div, mul_div_assoc]
        exact max_le_max (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _))
          (add_le_add (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _))
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hxPos hxy))
    simp only [A, add_div, ← max_div_div_right hyPos.le, ← max_div_div_right hxPos.le]
    exact add_le_add hK (max_le_max hF hP)
  intro m hm
  have hm₀Ici : (m₀ : ℝ) ∈ Set.Ici 2 := by
    change (2 : ℝ) ≤ m₀
    exact_mod_cast (show 2 ≤ m₀ by omega)
  have hmIci : (m : ℝ) ∈ Set.Ici 2 := by
    change (2 : ℝ) ≤ m
    exact_mod_cast (show 2 ≤ m by omega)
  have hmono : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀Pos : 0 < (m₀ : ℝ) := by linarith [show (2 : ℝ) ≤ m₀ from hm₀Ici]
  have hmPos : 0 < (m : ℝ) := hm₀Pos.trans_le hmono
  have hcast (k : ℕ) (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hstart : A m₀ ≤ (m₀ : ℝ) / 2 - 1 := by
    simpa only [AnalyticCriterion, A, hcast m₀ (by omega)] using _h
  have hnormalize (x : ℝ) (hx : 0 < x) : (x / 2 - 1) / x = 1 / 2 - 1 / x := by
    field_simp
  have hrat : A m / (m : ℝ) ≤ ((m : ℝ) / 2 - 1) / (m : ℝ) := calc
    _ ≤ A m₀ / (m₀ : ℝ) := hARatio hm₀Ici hmIci hmono
    _ ≤ 1 / 2 - 1 / (m₀ : ℝ) := by
      rw [← hnormalize _ hm₀Pos]
      exact div_le_div_of_nonneg_right hstart hm₀Pos.le
    _ ≤ 1 / 2 - 1 / (m : ℝ) := by
      linarith only [div_le_div_of_nonneg_left (zero_le_one' ℝ) hm₀Pos hmono]
    _ = _ := (hnormalize _ hmPos).symm
  have hAUpper := (div_le_div_iff_of_pos_right hmPos).mp hrat
  have hq : (m : ℝ) / 2 - 1 ≤ (q m : ℝ) := by
    have h := show m ≤ 2 * q m + 1 by unfold q; omega
    have hreal : (m : ℝ) ≤ 2 * (q m : ℝ) + 1 := by exact_mod_cast h
    linarith only [hreal]
  let M := m - 1
  have hFBound : (h3 M : ℝ) ≤ analyticF M := lemma9 M (by dsimp [M]; omega)
  have hPBound : (tau m : ℝ) + 1 ≤ analyticP M := tau_le_analyticP (by omega)
  have hFinal : inventoryBound d (analyticF M) + max (analyticF M) (analyticP M) ≤ (q m : ℝ) := by
    simpa only [A, M, hcast m (by omega)] using hAUpper.trans hq
  unfold Corollary5Criterion
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add, cast_inventoryBound, Nat.cast_max, Nat.cast_add, Nat.cast_one]
  exact (add_le_add (inventoryBound_mono_real d hFBound) (max_le_max hFBound hPBound)).trans hFinal

noncomputable def analyticThreshold (d : ℕ) : ℕ :=
  ⌈48 * (d : ℝ) ^ (3 / 2 : ℝ)⌉₊

/-- Rational upper bounds on the functions f and p used in Lemma 11. -/
private theorem analytic_envelopes (x M : ℝ) (hx : 0 ≤ x) (hM : 0 ≤ M) (hUpper : M ≤ 48 * x ^ 6) :
    analyticF M ≤ (29 / 5 : ℝ) * x ^ 2 + (13 / 4 : ℝ) * x + 6 ∧
      analyticP M ≤ 10 * x ^ 3 + 2 := by
  let a := (2 : ℝ) ^ (2 / 3 : ℝ) * (48 : ℝ) ^ (1 / 3 : ℝ)
  let b := (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * (48 : ℝ) ^ (1 / 6 : ℝ)
  have ha : a ≤ 29 / 5 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
    dsimp [a]
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 48)]
    norm_num [show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_two]
  have hb : b ≤ 13 / 4 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (6 : ℕ) ≠ 0)).mp
    dsimp [b]
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 48)]
    norm_num [show (1 / 3 : ℝ) * (6 : ℕ) = 2 by norm_num,
      show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num, Real.rpow_two]
  have hthird : (x ^ (6 : ℕ)) ^ (1 / 3 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hx,
      show ((6 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 by norm_num, Real.rpow_two]
  have hsixth : (x ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = x := by
    rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hx,
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hFAt : analyticF (48 * x ^ 6) = a * x ^ 2 + b * x + 6 := by
    simp only [analyticF, Real.mul_rpow (show (0 : ℝ) ≤ 48 by norm_num) (pow_nonneg hx 6),
      hthird, hsixth, a, b]
    ring
  constructor
  · calc
      analyticF M ≤ analyticF (48 * x ^ 6) := by
        unfold analyticF
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM hUpper (by norm_num))
            (by positivity)) (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hM hUpper (by norm_num)) (by positivity))) le_rfl
      _ = a * x ^ 2 + b * x + 6 := hFAt
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hb hx)) le_rfl
  · have hc : Real.sqrt 96 ≤ 10 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hsqrt := Real.sqrt_le_sqrt (show 2 * M ≤ 96 * x ^ 6 by linarith only [hUpper])
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 96 by norm_num),
      show x ^ 6 = (x ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hx 3)] at hsqrt
    exact add_le_add (hsqrt.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3))) le_rfl

/-- The two polynomial checks in Lemma 11 with the rational upper bounds. -/
private theorem analytic_polynomial_bounds (x : ℝ) (hx : 7 / 5 ≤ x) :
    let f := (29 / 5 : ℝ) * x ^ 2 + (13 / 4 : ℝ) * x + 6
    let p := 10 * x ^ 3 + 2
    (3 * x ^ 4 - 8) * f + p ≤ 24 * x ^ 6 - 1 ∧
      (3 * x ^ 4 - 11) * f + x ^ 4 - 3 + p ≤ 24 * x ^ 6 - 1 := by
  let f := (29 / 5 : ℝ) * x ^ 2 + (13 / 4 : ℝ) * x + 6
  let p := 10 * x ^ 3 + 2
  change (3 * x ^ 4 - 8) * f + p ≤ 24 * x ^ 6 - 1 ∧
    (3 * x ^ 4 - 11) * f + x ^ 4 - 3 + p ≤ 24 * x ^ 6 - 1
  let y := x - 2
  have hy : -(3 / 5 : ℝ) ≤ y := by dsimp [y]; linarith only [hx]
  -- Shift by 2 so that the linear factors are nonnegative on the entire range.
  have hlinear₁ : 0 ≤ 500 + 56 * y := by linarith only [hy]
  have hlinear₂ : 0 ≤ 2382 + 1003 * y := by linarith only [hy]
  have hquad₁ : 0 ≤ 7168 + 10240 * y := by linarith only [hy]
  have hquad₂ : 0 ≤ 7036 + 10080 * y := by linarith only [hy]
  have hquart₁ : 0 ≤ 5610 + 1389 * y := by linarith only [hy]
  have hquart₂ : 0 ≤ 5590 + 1389 * y := by linarith only [hy]
  constructor
  · have h : 0 ≤ 500 + 56 * y + y ^ 2 * (7168 + 10240 * y) +
        y ^ 4 * (5610 + 1389 * y) + 132 * y ^ 6 := by
      positivity
    have hexpand : 500 + 56 * y + y ^ 2 * (7168 + 10240 * y) +
        y ^ 4 * (5610 + 1389 * y) + 132 * y ^ 6 =
        20 * (24 * x ^ 6 - 1 - ((3 * x ^ 4 - 8) * f + p)) := by
      dsimp [y, f, p]
      ring
    rw [hexpand] at h
    linarith only [h]
  · have h : 0 ≤ 2382 + 1003 * y + y ^ 2 * (7036 + 10080 * y) +
        y ^ 4 * (5590 + 1389 * y) + 132 * y ^ 6 := by
      positivity
    have hexpand : 2382 + 1003 * y + y ^ 2 * (7036 + 10080 * y) +
        y ^ 4 * (5590 + 1389 * y) + 132 * y ^ 6 =
        20 * (24 * x ^ 6 - 1 - ((3 * x ^ 4 - 11) * f + x ^ 4 - 3 + p)) := by
      dsimp [y, f, p]
      ring
    rw [hexpand] at h
    linarith only [h]

private theorem analyticThreshold_criterion (d : ℕ) (hd : 3 ≤ d) :
    9 ≤ analyticThreshold d ∧ AnalyticCriterion d (analyticThreshold d) := by
  let m₀ := analyticThreshold d
  let M₀ : ℝ := ((m₀ - 1 : ℕ) : ℝ)
  let x := (d : ℝ) ^ (1 / 4 : ℝ)
  let f := (29 / 5 : ℝ) * x ^ 2 + (13 / 4 : ℝ) * x + 6
  let p := 10 * x ^ 3 + 2
  have hdReal : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxFour : x ^ 4 = (d : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    norm_num
  have hxSix : x ^ 6 = (d : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    congr 1
    norm_num
  have hm₀Eq : m₀ = ⌈48 * x ^ 6⌉₊ := by
    dsimp [m₀, analyticThreshold]
    rw [hxSix]
  have hdPower : (d : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ d by linarith only [hdReal]) (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  have hLower : (144 : ℝ) ≤ 48 * x ^ 6 := by rw [hxSix]; linarith only [hdReal, hdPower]
  have hCeil : 48 * x ^ 6 ≤ (m₀ : ℝ) := by rw [hm₀Eq]; exact Nat.le_ceil _
  have hm₀ : 9 ≤ m₀ := by
    have h : (9 : ℝ) ≤ m₀ := by linarith only [hLower, hCeil]
    exact_mod_cast h
  have hMUpper : M₀ ≤ 48 * x ^ 6 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 48 * x ^ 6 by positivity)
    rw [← hm₀Eq] at h
    dsimp only [M₀]
    rw [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_one]
    linarith only [h]
  obtain ⟨hF, hP⟩ : analyticF M₀ ≤ f ∧ analyticP M₀ ≤ p :=
    analytic_envelopes x M₀ hx (Nat.cast_nonneg _) hMUpper
  have hcrit : AnalyticCriterion d m₀ := by
    change inventoryBound d (analyticF M₀) + max (analyticF M₀) (analyticP M₀) ≤ (m₀ : ℝ) / 2 - 1
    by_cases hd3 : d = 3
    · have hxLe : x ≤ 4 / 3 := by
        apply (pow_le_pow_iff_left₀ hx (by norm_num) (by decide : (4 : ℕ) ≠ 0)).mp
        rw [hxFour, hd3]
        norm_num
      have hf : f ≤ 22 := by
        have hs := pow_le_pow_left₀ hx hxLe 2
        norm_num at hs
        dsimp only [f]
        linarith only [hs, hxLe]
      have hp : p ≤ 26 := by
        have hs := pow_le_pow_left₀ hx hxLe 3
        norm_num at hs
        dsimp only [p]
        linarith only [hs]
      have hmax : max (analyticF M₀) (analyticP M₀) ≤ 26 :=
        max_le ((hF.trans hf).trans (by norm_num)) (hP.trans hp)
      rw [inventoryBound, ite_eq_left hd3]
      linarith only [hF.trans hf, hmax, hLower, hCeil]
    · have hd4 : 4 ≤ d := by omega
      have hxLower : (7 / 5 : ℝ) ≤ x := by
        apply (pow_le_pow_iff_left₀ (by norm_num) hx (by decide : (4 : ℕ) ≠ 0)).mp
        rw [hxFour]
        have hd4Real : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        norm_num
        linarith only [hd4Real]
      obtain ⟨hfirst, hsecond⟩ := analytic_polynomial_bounds x hxLower
      change (3 * x ^ 4 - 8) * f + p ≤ 24 * x ^ 6 - 1 at hfirst
      change (3 * x ^ 4 - 11) * f + x ^ 4 - 3 + p ≤ 24 * x ^ 6 - 1 at hsecond
      have hbranches : inventoryBound d f + (f + p) ≤ 24 * x ^ 6 - 1 := by
        rw [inventoryBound, ite_eq_right hd3, Nat.cast_sub (show 9 ≤ 3 * d by omega),
          Nat.cast_sub (show 12 ≤ 3 * d by omega), Nat.cast_sub hd]
        simp only [Nat.cast_mul, Nat.cast_ofNat, ← hxFour]
        obtain h | h := le_total ((3 * x ^ 4 - 9) * f) ((3 * x ^ 4 - 12) * f + (x ^ 4 - 3))
        · rw [max_eq_right h]
          nlinarith only [hsecond]
        · rw [max_eq_left h]
          nlinarith only [hfirst]
      have hf : 0 ≤ f := by dsimp [f]; positivity
      have hp : 0 ≤ p := by dsimp [p]; positivity
      have hmax : max (analyticF M₀) (analyticP M₀) ≤ f + p :=
        max_le (by linarith only [hF, hp]) (by linarith only [hP, hf])
      exact (add_le_add (inventoryBound_mono_real d hF) hmax).trans
        (hbranches.trans (by linarith only [hCeil]))
  exact ⟨hm₀, hcrit⟩

/-- Lemma 11. The analytic threshold satisfies (14) and works for all larger moduli. -/
theorem lemma11 (_hd : 3 ≤ d) (_hm : analyticThreshold d ≤ m) :
    AnalyticCriterion d (analyticThreshold d) ∧ diameter d m = (d * q m : ℕ) := by
  obtain ⟨hm₀, hcrit⟩ := analyticThreshold_criterion d _hd
  exact ⟨hcrit, corollary5 _hd (by omega) (lemma10 _ _hd hm₀ hcrit m _hm)⟩

/-- The least starting modulus for which the §2 allocation check keeps succeeding. -/
noncomputable def bestFeasibleThreshold (d : ℕ) : ℕ :=
  sInf {m₀ : ℕ | 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → InventoryFeasible d m}

private noncomputable def selectorScale : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

private theorem selectorScale_pos : 0 < selectorScale := by
  unfold selectorScale
  positivity

private theorem selectorScale_cube : selectorScale ^ 3 = 2 := by
  unfold selectorScale
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The two leading terms of the total inventory, as a function of the sixth root of capacity. -/
private noncomputable def totalInventoryProfile (t : ℝ) : ℝ :=
  3 * selectorScale ^ 2 * t ^ 2 + 4 * selectorScale * t

private theorem twice_sqrt_le_binary_total (C : ℕ) (v : ℕ × ℕ)
    (hv : binaryInventoryAdmissible C v) : 2 * Real.sqrt (C : ℝ) ≤ (v.1 : ℝ) + (v.2 : ℝ) := by
  have hcap : C ≤ v.1 * v.2 := by
    by_cases hC : C = 0
    · simp [hC]
    · rw [binaryInventoryAdmissible, ite_eq_right hC] at hv
      exact hv.2.2
  have hcapReal : (C : ℝ) ≤ (v.1 : ℝ) * (v.2 : ℝ) := by exact_mod_cast hcap
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg C), hcapReal, sq_nonneg ((v.1 : ℝ) - (v.2 : ℝ))]

private theorem sqrt_le_sqrt_add_one {u v : ℝ} (hv : 0 ≤ v) (h : u ≤ v + 1) :
    Real.sqrt u ≤ Real.sqrt v + 1 := by
  refine (Real.sqrt_le_sqrt h).trans ((Real.sqrt_le_left (by positivity)).mpr ?_)
  nlinarith only [Real.sq_sqrt hv, Real.sqrt_nonneg v]

private theorem combinedInventory_total (s : ℕ) (ab pr : ℕ × ℕ) (high low : LiftDirection) :
    ∑ k : Fin 3, combinedInventory s ab pr high low k =
      2 * (ab.1 + ab.2 + pr.1 + pr.2) + s + (if 1 < s then 1 else 0) := by
  rcases ab with ⟨a, b⟩
  rcases pr with ⟨p, r⟩
  cases high <;> cases low <;> simp [combinedInventory, Fin.sum_univ_three] <;> omega

private theorem pareto_total_lower (M : ℕ) {v : InventoryVector} (hv : v ∈ paretoInventories M) :
    totalInventoryProfile ((M : ℝ) ^ (1 / 6 : ℝ)) - 12 ≤ ∑ k : Fin 3, (v k : ℝ) := by
  have hcandidate : v ∈ candidateInventories M := (Finset.mem_filter.mp hv).1
  obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp hcandidate
  obtain ⟨ab, hab, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨pr, hpr, hv⟩ := Finset.mem_biUnion.mp hv
  have htotal : 2 * (ab.1 + ab.2 + pr.1 + pr.2) + s ≤ ∑ k : Fin 3, v k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv <;> rw [hv, combinedInventory_total] <;> omega
  have htotalReal : 2 * ((ab.1 : ℝ) + ab.2 + pr.1 + pr.2) + s ≤ ∑ k : Fin 3, (v k : ℝ) := by
    exact_mod_cast htotal
  have hsOne := (Finset.mem_Icc.mp hs).1
  have hsPos : 0 < s := Nat.pos_of_ne_zero (by omega)
  have hsReal : 0 < (s : ℝ) := by exact_mod_cast hsPos
  have hsub : (s : ℝ) ≤ ((s - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hsOne, Nat.cast_one]
    linarith only
  have hdiv : (M : ℝ) / s ≤ ((M / s : ℕ) : ℝ) + 1 := by
    apply le_of_lt
    apply (div_lt_iff₀ hsReal).mpr
    have h := (Nat.div_lt_iff_lt_mul hsPos).mp (Nat.lt_succ_self (M / s))
    exact_mod_cast h
  let x := Real.sqrt (s : ℝ)
  let r := selectorScale * (M : ℝ) ^ (1 / 6 : ℝ)
  have hx : 0 < x := Real.sqrt_pos.mpr hsReal
  have hr : 0 ≤ r := mul_nonneg selectorScale_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hxSq : x ^ 2 = (s : ℝ) := Real.sq_sqrt hsReal.le
  have hrCube : r ^ 3 = 2 * Real.sqrt (M : ℝ) := by
    dsimp [r]
    rw [mul_pow, selectorScale_cube, ← Real.rpow_mul_natCast (Nat.cast_nonneg M), Real.sqrt_eq_rpow,
      show (1 / 6 : ℝ) * (3 : ℕ) = 1 / 2 by norm_num]
  have hfirst := sqrt_le_sqrt_add_one (Nat.cast_nonneg _) hdiv
  have hsecond := sqrt_le_sqrt_add_one (Nat.cast_nonneg _) hsub
  rw [Real.sqrt_div (Nat.cast_nonneg M)] at hfirst
  change Real.sqrt (M : ℝ) / x ≤ Real.sqrt ((M / s : ℕ) : ℝ) + 1 at hfirst
  change x ≤ Real.sqrt ((s - 1 : ℕ) : ℝ) + 1 at hsecond
  have hhigh := twice_sqrt_le_binary_total _ _ ((binaryInventories_spec _ _).mp hab).1
  have hlow := twice_sqrt_le_binary_total _ _ ((binaryInventories_spec _ _).mp hpr).1
  calc
    totalInventoryProfile ((M : ℝ) ^ (1 / 6 : ℝ)) - 12 = 3 * r ^ 2 + 4 * r - 12 := by
      dsimp [totalInventoryProfile, r]
      ring
    _ ≤ x ^ 2 + 2 * r ^ 3 / x + 4 * x - 8 := by
      have h : x ^ 2 + 2 * r ^ 3 / x + 4 * x - 8 =
          3 * r ^ 2 + 4 * r - 12 + (x - r + 2) ^ 2 + 2 * r * (x - r) ^ 2 / x := by
        field_simp [hx.ne']
        ring
      rw [h]
      linarith only [sq_nonneg (x - r + 2), show 0 ≤ 2 * r * (x - r) ^ 2 / x by positivity]
    _ ≤ _ := by
      rw [hxSq, hrCube, show 2 * (2 * Real.sqrt (M : ℝ)) / x =
        4 * (Real.sqrt (M : ℝ) / x) by ring]
      linarith only [htotalReal, hfirst, hsecond, hhigh, hlow]

private theorem sum_triple_inventory_prefix {k : ℕ} (hk : k ≤ d) (t : Triple d)
    (ht : t.val.val + 2 < k) (v : InventoryVector) :
    ∑ c : Fin k, (t.inventory v (Fin.castLE hk c) : ℝ) = ∑ j : Fin 3, (v j : ℝ) := by
  unfold Triple.inventory
  simp only [Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let c₀ : Fin k := ⟨t.val.val + j.val, by have := j.isLt; omega⟩
  have hcolor (c : Fin k) : t.color j = Fin.castLE hk c ↔ c₀ = c := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun i : Fin d => i.val) h)
    · intro h
      exact Fin.ext (congrArg (fun i : Fin k => i.val) h)
  simp [hcolor]

/-- All the coordinates of each triple inside the prefix contribute to its quotas. -/
private theorem prefix_inventory_bound {k : ℕ} (hk : k ≤ d) (L : ℝ) (hL : 0 ≤ L)
    (hweights : ∀ v ∈ paretoInventories (m - 1), L ≤ ∑ j : Fin 3, (v j : ℝ))
    (hfeasible : InventoryFeasible d m) :
    ((k - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ) * L ≤ (k : ℝ) * (q m : ℝ) := by
  obtain ⟨z, hz, hbudget⟩ := hfeasible
  let rows : Fin (k - 2) ↪ Triple d :=
    ⟨fun i => ⟨Fin.castLE (by omega) i, by
      change i.val + 2 < d
      have := i.isLt
      omega⟩, fun _ _ h => Fin.ext (congrArg (fun t : Triple d => t.val.val) h)⟩
  let contribution (c : Fin k) (t : Triple d) :=
    ∑ v ∈ paretoInventories (m - 1), (z t v : ℝ) * (t.inventory v (Fin.castLE hk c) : ℝ)
  have hrows (i : Fin (k - 2)) :
      ((d - k : ℕ) : ℝ) * L ≤ ∑ c : Fin k, contribution c (rows i) := by
    have hcount : d - k ≤ (rows i).selectorCount := by
      change d - k ≤ d - i.val - 2
      have := i.isLt
      omega
    have htotal : (∑ v ∈ paretoInventories (m - 1), (z (rows i) v : ℝ)) =
        ((rows i).selectorCount : ℝ) := by
      exact_mod_cast hz.2 (rows i)
    have hi : (rows i).val.val + 2 < k := by
      change i.val + 2 < k
      have := i.isLt
      omega
    calc
      _ ≤ ((rows i).selectorCount : ℝ) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hL
      _ = ∑ v ∈ paretoInventories (m - 1), (z (rows i) v : ℝ) * L := by
        rw [← Finset.sum_mul, htotal]
      _ ≤ ∑ v ∈ paretoInventories (m - 1), (z (rows i) v : ℝ) *
          (∑ j : Fin 3, (v j : ℝ)) :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hweights v hv) (Nat.cast_nonneg _)
      _ = _ := by
        dsimp only [contribution]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.mul_sum, sum_triple_inventory_prefix hk (rows i) hi v]
  have hcolors (c : Fin k) : (∑ i : Fin (k - 2), contribution c (rows i)) ≤ (q m : ℝ) := by
    let col := Fin.castLE hk c
    have hb : (allocationInventory (m - 1) z col : ℝ) ≤ (q m : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ _).trans (hbudget col)
    unfold allocationInventory at hb
    push_cast at hb
    change (connectorInventory col : ℝ) + ∑ t : Triple d, contribution c t ≤ (q m : ℝ) at hb
    calc
      _ = ∑ t ∈ (Finset.univ.map rows), contribution c t := by rw [Finset.sum_map]
      _ ≤ ∑ t : Triple d, contribution c t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ =>
          Finset.sum_nonneg fun v _ => by positivity
      _ ≤ _ := by linarith only [hb, Nat.cast_nonneg (α := ℝ) (connectorInventory col)]
  calc
    _ = ∑ _ : Fin (k - 2), ((d - k : ℕ) : ℝ) * L := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ i : Fin (k - 2), ∑ c : Fin k, contribution c (rows i) :=
      Finset.sum_le_sum fun i _ => hrows i
    _ = ∑ c : Fin k, ∑ i : Fin (k - 2), contribution c (rows i) := Finset.sum_comm
    _ ≤ ∑ _ : Fin k, (q m : ℝ) := Finset.sum_le_sum fun c _ => hcolors c
    _ = _ := by simp [nsmul_eq_mul]

private theorem selectorScale_le_two : selectorScale ≤ 2 := by
  apply (pow_le_pow_iff_left₀ selectorScale_pos.le (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [selectorScale_cube]
  norm_num

private theorem totalInventoryProfile_le {u t : ℝ} (hu : 0 ≤ u) (h : u ≤ t) :
    totalInventoryProfile u ≤ totalInventoryProfile t := by
  have hk := selectorScale_pos.le
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h 2) (by positivity))
    (mul_le_mul_of_nonneg_left h (by positivity))

private theorem totalInventoryProfile_upper {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) (htx : t ≤ 4 * x) :
    totalInventoryProfile t ≤ 224 * x ^ 2 := by
  refine (totalInventoryProfile_le ht htx).trans ?_
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hk := pow_le_pow_left₀ selectorScale_pos.le selectorScale_le_two 2
  norm_num at hk
  unfold totalInventoryProfile
  nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg x),
    mul_le_mul_of_nonneg_right selectorScale_le_two hx₀, mul_le_mul_of_nonneg_right hx hx₀]

private theorem analyticF_eq_totalInventoryProfile (M : ℝ) (hM : 0 ≤ M) :
    3 * analyticF M = totalInventoryProfile (M ^ (1 / 6 : ℝ)) + 18 := by
  have hk : selectorScale ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    unfold selectorScale
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
  have hroot : (M ^ (1 / 6 : ℝ)) ^ 2 = M ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hM, show (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 by norm_num]
  unfold totalInventoryProfile analyticF
  rw [hk, hroot]
  unfold selectorScale
  ring

private theorem sixthRoot_sixthPow (t : ℝ) (ht : 0 ≤ t) : (t ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = t := by
  rw [← Real.rpow_natCast t 6, ← Real.rpow_mul ht,
    show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Sufficient budget at a modulus obtained by rounding the trial capacity down. -/
private theorem analyticCriterion_of_totalInventoryProfile {x t : ℝ} (hd : 4 ≤ d)
    (hx : 1 ≤ x) (hxd : x ^ 4 = (d : ℝ)) (ht : 0 ≤ t) (htx : t ≤ 4 * x)
    (hmLo : t ^ 6 ≤ (m : ℝ)) (hmHi : ((m - 1 : ℕ) : ℝ) ≤ t ^ 6)
    (hgap : 200 * (d : ℝ) ≤ t ^ 6 / 2 - (d : ℝ) * totalInventoryProfile t) : AnalyticCriterion d m := by
  let M : ℝ := ((m - 1 : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hx₂ : x ^ 2 ≤ (d : ℝ) := by rw [← hxd]; exact pow_le_pow_right₀ hx (by decide)
  have hx₃ : x ^ 3 ≤ (d : ℝ) := by rw [← hxd]; exact pow_le_pow_right₀ hx (by decide)
  have hroot : M ^ (1 / 6 : ℝ) ≤ t := by
    rw [← sixthRoot_sixthPow t ht]
    exact Real.rpow_le_rpow hM hmHi (by norm_num)
  have hF : 3 * analyticF M ≤ totalInventoryProfile t + 18 := by
    rw [analyticF_eq_totalInventoryProfile M hM]
    exact add_le_add (totalInventoryProfile_le (Real.rpow_nonneg hM _) hroot) le_rfl
  have hF₀ : 0 ≤ analyticF M := by unfold analyticF; positivity
  have hFUpper : analyticF M ≤ 130 * (d : ℝ) := by
    linarith only [hF, totalInventoryProfile_upper hx ht htx, hx₂, hd₁]
  have hPUpper : analyticP M ≤ 130 * (d : ℝ) := by
    have h := Real.sqrt_le_sqrt (show 2 * M ≤ 2 * t ^ 6 by linarith only [hmHi])
    have hroot : Real.sqrt (2 * t ^ 6) = Real.sqrt 2 * t ^ 3 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show t ^ 6 = (t ^ 3) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg ht 3)]
    rw [hroot] at h
    have htwo : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hcube := pow_le_pow_left₀ ht htx 3
    unfold analyticP
    nlinarith only [h, mul_le_mul_of_nonneg_right htwo (pow_nonneg ht 3), hcube, hx₃, hd₁]
  have hK : inventoryBound d (analyticF M) ≤ (3 * (d : ℝ)) * analyticF M + d := by
    rw [inventoryBound, ite_eq_right (show d ≠ 3 by omega)]
    have h₉ : (((3 * d - 9 : ℕ)) : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast Nat.sub_le (3 * d) 9
    have h₁₂ : (((3 * d - 12 : ℕ)) : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast Nat.sub_le (3 * d) 12
    have h₃ : ((d - 3 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 3
    exact max_le ((mul_le_mul_of_nonneg_right h₉ hF₀).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))) (add_le_add (mul_le_mul_of_nonneg_right h₁₂ hF₀) h₃)
  change inventoryBound d (analyticF M) + max (analyticF M) (analyticP M) ≤ (m : ℝ) / 2 - 1
  nlinarith only [hK, max_le hFUpper hPUpper, hgap, hmLo, hd₁,
    mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- Necessary budget at a modulus obtained by rounding the trial capacity up. -/
private theorem gap_of_inventoryFeasible {x t : ℝ}
    (hx : 2 ≤ x) (hxd : x ^ 4 = (d : ℝ)) (ht : 0 ≤ t) (htx : t ≤ 4 * x)
    (hm : t ^ 6 ≤ ((m - 1 : ℕ) : ℝ)) (hfeasible : InventoryFeasible d m) :
    -(700 * (d : ℝ)) ≤ (m : ℝ) / 2 - (d : ℝ) * totalInventoryProfile t := by
  let k := ceilSqrt d
  let L := max 0 (totalInventoryProfile t - 12)
  have hxd₂ : Real.sqrt (d : ℝ) = x ^ 2 := by
    rw [← hxd, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x)]
  have hx₂ : 3 ≤ x ^ 2 := by nlinarith only [hx, sq_nonneg (x - 2)]
  have hk₁ : x ^ 2 ≤ (k : ℝ) := by
    rw [← hxd₂, show k = ⌈Real.sqrt (d : ℝ)⌉₊ from ceilSqrt_spec d]
    exact Nat.le_ceil _
  have hk₂ : (k : ℝ) ≤ x ^ 2 + 1 := by
    rw [← hxd₂]
    exact (cast_ceilSqrt_lt d).le
  have hdpos : 0 < d := by
    have h : 0 < (d : ℝ) := by rw [← hxd]; positivity
    exact_mod_cast h
  have hk : k ≤ d := (ceilSqrt_le_iff d d).mpr (Nat.le_mul_of_pos_right d hdpos)
  have hkTwo : 2 ≤ k := by
    have h : (2 : ℝ) ≤ k := by linarith only [hk₁, hx₂]
    exact_mod_cast h
  have hkPos : 0 < (k : ℝ) := by linarith only [hk₁, hx₂]
  have hw (v : InventoryVector) (hv : v ∈ paretoInventories (m - 1)) :
      L ≤ ∑ j : Fin 3, (v j : ℝ) := by
    have hroot : t ≤ (((m - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) := by
      conv_lhs => rw [← sixthRoot_sixthPow t ht]
      exact Real.rpow_le_rpow (pow_nonneg ht 6) hm (by norm_num)
    apply max_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    exact (sub_le_sub_right (totalInventoryProfile_le ht hroot) 12).trans (pareto_total_lower _ hv)
  have hsum := prefix_inventory_bound hk L (le_max_left 0 _) hw hfeasible
  rw [Nat.cast_sub hkTwo, Nat.cast_ofNat, Nat.cast_sub hk] at hsum
  have hcoeff : ((d : ℝ) - 3 * x ^ 2) * (k : ℝ) ≤ ((k : ℝ) - 2) * ((d : ℝ) - k) := by
    nlinarith only [hxd, hkPos.le,
      mul_nonneg hkPos.le (sub_nonneg.mpr hk₂), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hk₁)]
  have hq : ((d : ℝ) - 3 * x ^ 2) * L ≤ (q m : ℝ) := by
    apply (mul_le_mul_iff_right₀ hkPos).mp
    calc
      _ = (((d : ℝ) - 3 * x ^ 2) * (k : ℝ)) * L := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcoeff (le_max_left 0 _)).trans hsum
  have hcoeff₀ : 0 ≤ (d : ℝ) - 3 * x ^ 2 := by
    nlinarith only [hxd, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₂)]
  have hnecessary : ((d : ℝ) - 3 * x ^ 2) * (totalInventoryProfile t - 12) ≤ (q m : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) hcoeff₀).trans hq
  have herror : 3 * x ^ 2 * totalInventoryProfile t ≤ 672 * (d : ℝ) := by
    calc
      _ ≤ (3 * x ^ 2) * (224 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (totalInventoryProfile_upper (by linarith only [hx]) ht htx)
          (by positivity)
      _ = _ := by rw [← hxd]; ring
  have hqUpper : (q m : ℝ) ≤ (m : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self m 2
  nlinarith only [hnecessary, herror, hqUpper, sq_nonneg x, Nat.cast_nonneg (α := ℝ) d]

private noncomputable def thresholdScale : ℝ := Real.sqrt (Real.sqrt 6 * selectorScale)

private noncomputable def thresholdCorrection : ℝ := 1 / (3 * selectorScale)

private theorem thresholdScale_pos : 0 < thresholdScale := by
  have hk := selectorScale_pos
  unfold thresholdScale
  positivity

private theorem thresholdScale_lt_four : thresholdScale < 4 := by
  have hs : Real.sqrt 6 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h := mul_le_mul hs selectorScale_le_two selectorScale_pos.le (by norm_num : (0 : ℝ) ≤ 3)
  unfold thresholdScale
  exact ((Real.sqrt_le_left (show (0 : ℝ) ≤ 3 by norm_num)).mpr
    (h.trans (by norm_num))).trans_lt (by norm_num)

private theorem thresholdScale_sq : thresholdScale ^ 2 = Real.sqrt 6 * selectorScale := by
  unfold thresholdScale
  exact Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) selectorScale_pos.le)

private theorem thresholdScale_fourth : thresholdScale ^ 4 = 6 * selectorScale ^ 2 := by
  rw [show thresholdScale ^ 4 = (thresholdScale ^ 2) ^ 2 by ring, thresholdScale_sq, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

private theorem thresholdScale_sixth : thresholdScale ^ 6 = 12 * Real.sqrt 6 := by
  rw [show thresholdScale ^ 6 = (thresholdScale ^ 2) ^ 3 by ring, thresholdScale_sq, mul_pow,
    selectorScale_cube, show (Real.sqrt 6) ^ 3 = (Real.sqrt 6) ^ 2 * Real.sqrt 6 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

private theorem selectorScale_mul_thresholdCorrection : selectorScale * thresholdCorrection = 1 / 3 := by
  unfold thresholdCorrection
  field_simp [selectorScale_pos.ne']

private theorem thresholdScale_correction :
    6 * thresholdScale ^ 5 * thresholdCorrection = 12 * (24 : ℝ) ^ (1 / 4 : ℝ) := by
  have hproduct : (selectorScale * thresholdScale) ^ 4 = 24 := by
    rw [mul_pow, thresholdScale_fourth]
    calc
      _ = 6 * (selectorScale ^ 3) ^ 2 := by ring
      _ = _ := by rw [selectorScale_cube]; norm_num
  have hroot : ((24 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 24 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 24)]
    norm_num
  have hroot₀ : 0 ≤ (24 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hscale₀ := mul_nonneg selectorScale_pos.le thresholdScale_pos.le
  have heq : selectorScale * thresholdScale = (24 : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_antisymm ((pow_le_pow_iff_left₀ hscale₀ hroot₀ (by decide : (4 : ℕ) ≠ 0)).mp ?_)
      ((pow_le_pow_iff_left₀ hroot₀ hscale₀ (by decide : (4 : ℕ) ≠ 0)).mp ?_)
    · rw [hproduct, hroot]
    · rw [hproduct, hroot]
  rw [← heq, show thresholdScale ^ 5 = thresholdScale ^ 4 * thresholdScale by ring,
    thresholdScale_fourth]
  linear_combination (36 * selectorScale * thresholdScale) * selectorScale_mul_thresholdCorrection

private noncomputable def trialRoot (x c : ℝ) : ℝ :=
  thresholdScale * x + (thresholdCorrection + c / x)

private noncomputable def sixthPowRemainder (w : ℝ) : ℝ :=
  15 * thresholdScale ^ 4 + 20 * thresholdScale ^ 3 * w +
    15 * thresholdScale ^ 2 * w ^ 2 + 6 * thresholdScale * w ^ 3 + w ^ 4

private theorem trialRoot_pow (x c : ℝ) (hx : x ≠ 0) :
    let z := thresholdCorrection + c / x
    trialRoot x c ^ 6 =
      thresholdScale ^ 6 * x ^ 6 + 6 * thresholdScale ^ 5 * thresholdCorrection * x ^ 5 +
        x ^ 4 * (6 * thresholdScale ^ 5 * c + z ^ 2 * sixthPowRemainder (z / x)) := by
  let z := thresholdCorrection + c / x
  let w := z / x
  change trialRoot x c ^ 6 = thresholdScale ^ 6 * x ^ 6 +
    6 * thresholdScale ^ 5 * thresholdCorrection * x ^ 5 +
    x ^ 4 * (6 * thresholdScale ^ 5 * c + z ^ 2 * sixthPowRemainder w)
  have hroot : trialRoot x c = x * (thresholdScale + w) := by
    dsimp [trialRoot, w, z]
    field_simp [hx]
  have hexpand : (thresholdScale + w) ^ 6 =
      thresholdScale ^ 6 + 6 * thresholdScale ^ 5 * w + w ^ 2 * sixthPowRemainder w := by
    unfold sixthPowRemainder
    ring
  rw [hroot, mul_pow, hexpand]
  dsimp [w, z]
  field_simp [hx]
  ring

private theorem trialRoot_gap (x c : ℝ) (hx : x ≠ 0) :
    let z := thresholdCorrection + c / x
    trialRoot x c ^ 6 / 2 - x ^ 4 * totalInventoryProfile (trialRoot x c) =
      x ^ 4 * (12 * selectorScale ^ 2 * thresholdScale * c +
        z ^ 2 * (sixthPowRemainder (z / x) / 2 - 3 * selectorScale ^ 2) - 4 * selectorScale * z) := by
  let a := thresholdScale
  let b := thresholdCorrection
  let k := selectorScale
  let z := b + c / x
  change trialRoot x c ^ 6 / 2 - x ^ 4 * totalInventoryProfile (trialRoot x c) =
    x ^ 4 * (12 * k ^ 2 * a * c + z ^ 2 * (sixthPowRemainder (z / x) / 2 - 3 * k ^ 2) - 4 * k * z)
  have ha : a ^ 4 = 6 * k ^ 2 := thresholdScale_fourth
  have hb : k * b = 1 / 3 := selectorScale_mul_thresholdCorrection
  have hA : a ^ 6 / 2 = 3 * k ^ 2 * a ^ 2 := by linear_combination (a ^ 2 / 2) * ha
  have hC : 3 * a ^ 5 - 6 * k ^ 2 * a = 12 * k ^ 2 * a := by linear_combination (3 * a) * ha
  have hB : (6 * a ^ 5 * b) / 2 = 6 * k ^ 2 * a * b + 4 * k * a := by
    linear_combination b * hC + (12 * k * a) * hb
  have hz : x * z = b * x + c := by
    dsimp [z]
    field_simp [hx]
  have hT : x ^ 4 * totalInventoryProfile (trialRoot x c) =
      3 * k ^ 2 * a ^ 2 * x ^ 6 + (6 * k ^ 2 * a * b + 4 * k * a) * x ^ 5 +
        x ^ 4 * (6 * k ^ 2 * a * c + 3 * k ^ 2 * z ^ 2 + 4 * k * z) := by
    rw [show trialRoot x c = a * x + z from rfl]
    change x ^ 4 * (3 * k ^ 2 * (a * x + z) ^ 2 + 4 * k * (a * x + z)) = _
    linear_combination (6 * k ^ 2 * a * x ^ 4) * hz
  rw [trialRoot_pow x c hx, hT]
  change (a ^ 6 * x ^ 6 + 6 * a ^ 5 * b * x ^ 5 +
    x ^ 4 * (6 * a ^ 5 * c + z ^ 2 * sixthPowRemainder (z / x))) / 2 -
    (3 * k ^ 2 * a ^ 2 * x ^ 6 + (6 * k ^ 2 * a * b + 4 * k * a) * x ^ 5 +
      x ^ 4 * (6 * k ^ 2 * a * c + 3 * k ^ 2 * z ^ 2 + 4 * k * z)) = _
  linear_combination (x ^ 6) * hA + (x ^ 5) * hB + (x ^ 4 * c) * hC

private theorem tendsto_trialCorrection (c : ℝ) :
    Tendsto (fun x : ℝ => thresholdCorrection + c / x) atTop (𝓝 thresholdCorrection) ∧
      Tendsto (fun x : ℝ => (thresholdCorrection + c / x) / x) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hz : Tendsto (fun x : ℝ => thresholdCorrection + c / x) atTop (𝓝 thresholdCorrection) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_const_nhds (x := thresholdCorrection)).add (hi.const_mul c)
  exact ⟨hz, by simpa only [div_eq_mul_inv, mul_zero] using hz.mul hi⟩

private theorem tendsto_sixthPowRemainder (c : ℝ) :
    Tendsto (fun x : ℝ => sixthPowRemainder ((thresholdCorrection + c / x) / x)) atTop
      (𝓝 (15 * thresholdScale ^ 4)) := by
  have hcont : Continuous sixthPowRemainder := by unfold sixthPowRemainder; fun_prop
  have hpoint : ContinuousAt sixthPowRemainder 0 := hcont.continuousAt
  simpa [Function.comp_def, sixthPowRemainder] using hpoint.tendsto.comp (tendsto_trialCorrection c).2

private theorem tendsto_trialRoot_error (c : ℝ) :
    Tendsto (fun x : ℝ =>
      (trialRoot x c ^ 6 - (thresholdScale ^ 6 * x ^ 6 +
        6 * thresholdScale ^ 5 * thresholdCorrection * x ^ 5)) / x ^ 4) atTop
      (𝓝 (6 * thresholdScale ^ 5 * c + thresholdCorrection ^ 2 * (15 * thresholdScale ^ 4))) := by
  have hz := (tendsto_trialCorrection c).1
  have hR := tendsto_sixthPowRemainder c
  refine ((hz.pow 2).mul hR |>.const_add (6 * thresholdScale ^ 5 * c)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  symm
  apply (div_eq_iff (pow_ne_zero 4 hx.ne')).mpr
  have h := trialRoot_pow x c hx.ne'
  dsimp only at h
  linear_combination h

private theorem tendsto_trialRoot_gap (c : ℝ) :
    Tendsto (fun x : ℝ => (trialRoot x c ^ 6 / 2 - x ^ 4 *
      totalInventoryProfile (trialRoot x c)) / x ^ 4) atTop
      (𝓝 (12 * selectorScale ^ 2 * thresholdScale * c + 10 / 3)) := by
  have hz := (tendsto_trialCorrection c).1
  have hR := tendsto_sixthPowRemainder c
  have h := ((((hz.pow 2).mul ((hR.div_const 2).sub_const (3 * selectorScale ^ 2))).const_add
    (12 * selectorScale ^ 2 * thresholdScale * c)).sub (hz.const_mul (4 * selectorScale)))
  have hlimit : 12 * selectorScale ^ 2 * thresholdScale * c +
        thresholdCorrection ^ 2 * (15 * thresholdScale ^ 4 / 2 - 3 * selectorScale ^ 2) -
        4 * selectorScale * thresholdCorrection =
      12 * selectorScale ^ 2 * thresholdScale * c + 10 / 3 := by
    rw [thresholdScale_fourth]
    nlinarith only [selectorScale_mul_thresholdCorrection,
      congrArg (fun u : ℝ => u ^ 2) selectorScale_mul_thresholdCorrection]
  rw [hlimit] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  symm
  apply (div_eq_iff (pow_ne_zero 4 hx.ne')).mpr
  rw [trialRoot_gap x c hx.ne']
  ring

private theorem trialRoot_eventually (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 2 ≤ trialRoot x c ∧ trialRoot x c ≤ 4 * x := by
  have hp : Tendsto (fun x : ℝ => thresholdScale + (thresholdCorrection + c / x) / x)
      atTop (𝓝 thresholdScale) := by
    simpa only [add_zero] using (tendsto_trialCorrection c).2.const_add thresholdScale
  have hlo := hp.eventually (lt_mem_nhds (show thresholdScale / 2 < thresholdScale by
    linarith only [thresholdScale_pos]))
  have hhi := hp.eventually (gt_mem_nhds thresholdScale_lt_four)
  filter_upwards [eventually_ge_atTop (max 2 (4 / thresholdScale)), hlo, hhi] with x hx hlo hhi
  have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
  have hx₀ : 0 < x := by linarith only [hx₂]
  have hxLower : 4 ≤ x * thresholdScale :=
    (div_le_iff₀ thresholdScale_pos).mp ((le_max_right _ _).trans hx)
  have hfactor : trialRoot x c = x * (thresholdScale + (thresholdCorrection + c / x) / x) := by
    unfold trialRoot
    field_simp [hx₀.ne']
  change thresholdScale / 2 < thresholdScale + (thresholdCorrection + c / x) / x at hlo
  change thresholdScale + (thresholdCorrection + c / x) / x < 4 at hhi
  refine ⟨hx₂, ?_, ?_⟩
  · rw [hfactor]
    nlinarith only [hxLower, mul_le_mul_of_nonneg_left hlo.le hx₀.le]
  · rw [hfactor, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hhi.le hx₀.le

private theorem trialRoot_error_bounded (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      |trialRoot x c ^ 6 - (thresholdScale ^ 6 * x ^ 6 +
        6 * thresholdScale ^ 5 * thresholdCorrection * x ^ 5)| ≤ C * x ^ 4 := by
  let L := 6 * thresholdScale ^ 5 * c + thresholdCorrection ^ 2 * (15 * thresholdScale ^ 4)
  let error (x : ℝ) := trialRoot x c ^ 6 - (thresholdScale ^ 6 * x ^ 6 +
    6 * thresholdScale ^ 5 * thresholdCorrection * x ^ 5)
  have hlim : Tendsto (fun x : ℝ => error x / x ^ 4) atTop (𝓝 L) := tendsto_trialRoot_error c
  have hlo := hlim.eventually (lt_mem_nhds (show L - 1 < L by linarith))
  have hhi := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
  refine ⟨|L| + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlo, hhi] with x hx hlo hhi
  change L - 1 < error x / x ^ 4 at hlo
  change error x / x ^ 4 < L + 1 at hhi
  have habs : |error x / x ^ 4| ≤ |L| + 1 :=
    abs_le.mpr ⟨by linarith only [hlo, neg_abs_le L], by linarith only [hhi, le_abs_self L]⟩
  rw [abs_div, abs_of_pos (pow_pos hx 4)] at habs
  exact (div_le_iff₀ (pow_pos hx 4)).mp habs

/-- Remark 4. The asymptotic estimate concerns the allocation procedure. -/
theorem remark4 :
    Asymptotics.IsBigO Filter.atTop
      (fun d : ℕ =>
        (bestFeasibleThreshold d : ℝ) -
          (12 * Real.sqrt 6 * (d : ℝ) ^ (3 / 2 : ℝ) +
            12 * (24 : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ)))
      (fun d : ℕ => (d : ℝ)) := by
  let slope := 12 * selectorScale ^ 2 * thresholdScale
  have hslope : 0 < slope := by
    have hk := selectorScale_pos
    have ha := thresholdScale_pos
    dsimp only [slope]
    positivity
  let cLo := (-(702 : ℝ) - 10 / 3) / slope
  let cHi := ((201 : ℝ) - 10 / 3) / slope
  have hLoLimit : slope * cLo + 10 / 3 = -702 := by
    dsimp only [cLo]
    field_simp [hslope.ne']
    ring
  have hHiLimit : slope * cHi + 10 / 3 = 201 := by
    dsimp only [cHi]
    field_simp [hslope.ne']
    ring
  have hLoTendsto := tendsto_trialRoot_gap cLo
  change Tendsto _ _ (𝓝 (slope * cLo + 10 / 3)) at hLoTendsto
  rw [hLoLimit] at hLoTendsto
  have hHiTendsto := tendsto_trialRoot_gap cHi
  change Tendsto _ _ (𝓝 (slope * cHi + 10 / 3)) at hHiTendsto
  rw [hHiLimit] at hHiTendsto
  have hLoGap := hLoTendsto.eventually (gt_mem_nhds (show (-(702 : ℝ)) < -701 by norm_num))
  have hHiGap := hHiTendsto.eventually (lt_mem_nhds (show (200 : ℝ) < 201 by norm_num))
  obtain ⟨CL, hCL, hLoError⟩ := trialRoot_error_bounded cLo
  obtain ⟨CU, hCU, hHiError⟩ := trialRoot_error_bounded cHi
  let rankScale (d : ℕ) := (d : ℝ) ^ (1 / 4 : ℝ)
  have hrank : Tendsto rankScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  refine Asymptotics.IsBigO.of_bound (CL + CU + 2) ?_
  filter_upwards [hrank.eventually (trialRoot_eventually cLo),
    hrank.eventually (trialRoot_eventually cHi), hrank.eventually hLoGap, hrank.eventually hHiGap,
    hrank.eventually hLoError, hrank.eventually hHiError, eventually_ge_atTop (4 : ℕ)]
    with d hLo hHi hLoGap hHiGap hLoError hHiError hd
  let x := rankScale d
  let tLo := trialRoot x cLo
  let tHi := trialRoot x cHi
  obtain ⟨hx, htLo, hLoScale⟩ : 2 ≤ x ∧ 2 ≤ tLo ∧ tLo ≤ 4 * x := hLo
  obtain ⟨_, htHi, hHiScale⟩ : 2 ≤ x ∧ 2 ≤ tHi ∧ tHi ≤ 4 * x := hHi
  have hxpos : 0 < x := by linarith only [hx]
  have htLo₀ : 0 ≤ tLo := by linarith only [htLo]
  have htHi₀ : 0 ≤ tHi := by linarith only [htHi]
  have hx₄ : x ^ 4 = (d : ℝ) := by
    dsimp only [x, rankScale]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    norm_num
  have hx₅ : x ^ 5 = (d : ℝ) ^ (5 / 4 : ℝ) := by
    dsimp only [x, rankScale]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    congr 1
    norm_num
  have hx₆ : x ^ 6 = (d : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp only [x, rankScale]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    congr 1
    norm_num
  have hdReal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hLoSlack : tLo ^ 6 / 2 - (d : ℝ) * totalInventoryProfile tLo ≤ -(701 * (d : ℝ)) := by
    have h := (div_lt_iff₀ (pow_pos hxpos 4)).mp
      (show (tLo ^ 6 / 2 - x ^ 4 * totalInventoryProfile tLo) / x ^ 4 < -701 from hLoGap)
    rw [hx₄] at h
    linarith only [h]
  have hHiSlack : 200 * (d : ℝ) ≤ tHi ^ 6 / 2 - (d : ℝ) * totalInventoryProfile tHi := by
    have h := (lt_div_iff₀ (pow_pos hxpos 4)).mp
      (show 200 < (tHi ^ 6 / 2 - x ^ 4 * totalInventoryProfile tHi) / x ^ 4 from hHiGap)
    rw [hx₄] at h
    exact h.le
  let mLo := ⌈tLo ^ 6⌉₊ + 1
  let mHi := ⌊tHi ^ 6⌋₊ + 1
  have hmLoCapacity : tLo ^ 6 ≤ ((mLo - 1 : ℕ) : ℝ) := by
    simpa only [mLo, Nat.add_sub_cancel] using Nat.le_ceil (tLo ^ 6)
  have hmLoLower : tLo ^ 6 ≤ (mLo : ℝ) := by
    dsimp only [mLo]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hmLoUpper : (mLo : ℝ) ≤ tLo ^ 6 + 2 := by
    dsimp only [mLo]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (pow_nonneg htLo₀ 6)]
  have hmHiCapacity : ((mHi - 1 : ℕ) : ℝ) ≤ tHi ^ 6 := by
    simpa only [mHi, Nat.add_sub_cancel] using Nat.floor_le (pow_nonneg htHi₀ 6)
  have hmHiLower : tHi ^ 6 ≤ (mHi : ℝ) := by
    simpa only [mHi, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (tHi ^ 6)).le
  have hmHiUpper : (mHi : ℝ) ≤ tHi ^ 6 + 1 := by
    dsimp only [mHi]
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (pow_nonneg htHi₀ 6)) le_rfl
  have hloInfeasible : ¬ InventoryFeasible d mLo := by
    intro h
    have hnecessary := gap_of_inventoryFeasible hx hx₄ htLo₀ hLoScale hmLoCapacity h
    linarith only [hnecessary, hLoSlack, hmLoUpper, hdReal]
  have hmHiNine : 9 ≤ mHi := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) htHi 6
    norm_num at h
    have hb : (9 : ℝ) ≤ mHi := by linarith only [h, hmHiLower]
    exact_mod_cast hb
  have hcriterion := analyticCriterion_of_totalInventoryProfile hd (by linarith only [hx]) hx₄
    htHi₀ hHiScale hmHiLower hmHiCapacity hHiSlack
  let eligible : Set ℕ := {m₀ | 2 ≤ m₀ ∧ ∀ m, m₀ ≤ m → InventoryFeasible d m}
  have hmHiEligible : mHi ∈ eligible := by
    refine ⟨by omega, fun m hm => ?_⟩
    exact inventoryFeasible_of_corollary5Criterion (by omega) (by omega)
      (lemma10 mHi (by omega) hmHiNine hcriterion m hm)
  have hthreshold : bestFeasibleThreshold d ∈ eligible := Nat.sInf_mem ⟨mHi, hmHiEligible⟩
  have hlo : mLo < bestFeasibleThreshold d := by
    apply lt_of_not_ge
    intro h
    exact hloInfeasible (hthreshold.2 mLo h)
  have hhi : bestFeasibleThreshold d ≤ mHi := Nat.sInf_le hmHiEligible
  have hloReal : (mLo : ℝ) ≤ bestFeasibleThreshold d := by exact_mod_cast hlo.le
  have hhiReal : (bestFeasibleThreshold d : ℝ) ≤ mHi := by exact_mod_cast hhi
  let center := 12 * Real.sqrt 6 * (d : ℝ) ^ (3 / 2 : ℝ) +
    12 * (24 : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (5 / 4 : ℝ)
  have hcenter : thresholdScale ^ 6 * x ^ 6 +
      6 * thresholdScale ^ 5 * thresholdCorrection * x ^ 5 = center := by
    rw [thresholdScale_sixth, thresholdScale_correction, hx₅, hx₆]
  have hLoError : |tLo ^ 6 - center| ≤ CL * (d : ℝ) := by
    simpa only [← hcenter, ← hx₄] using hLoError
  have hHiError : |tHi ^ 6 - center| ≤ CU * (d : ℝ) := by
    simpa only [← hcenter, ← hx₄] using hHiError
  change ‖(bestFeasibleThreshold d : ℝ) - center‖ ≤ (CL + CU + 2) * ‖(d : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg d)]
  apply abs_le.mpr
  constructor
  · nlinarith only [(abs_le.mp hLoError).1, hmLoLower, hloReal,
      mul_nonneg hCU (Nat.cast_nonneg (α := ℝ) d), hdReal]
  · nlinarith only [(abs_le.mp hHiError).2, hmHiUpper, hhiReal,
      mul_nonneg hCL (Nat.cast_nonneg (α := ℝ) d), hdReal]

/-- Theorem 1. For each matrix size n ≥ 2, the diameter is (n - 1)⌊m/2⌋ eventually. -/
theorem theorem1 (n : ℕ) (_hn : 2 ≤ n) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → diameter (n - 1) m = ((n - 1) * q m : ℕ) := by
  let d := n - 1
  change ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m → diameter d m = (d * q m : ℕ)
  have hd : 1 ≤ d := by dsimp [d]; omega
  rcases eq_or_lt_of_le hd with hd₁ | hd₁
  · refine ⟨1, by decide, fun m hm => ?_⟩
    simpa only [← hd₁, one_mul] using diameter_rank_one (m := m) (by omega)
  · rcases eq_or_lt_of_le (show 2 ≤ d by omega) with hd₂ | hd₂
    · refine ⟨12, by decide, fun m hm => ?_⟩
      simpa only [← hd₂] using corollary4 (m := m) hm
    · have hd₃ : 3 ≤ d := by omega
      obtain ⟨hstart, _⟩ := analyticThreshold_criterion d hd₃
      exact ⟨analyticThreshold d, by omega, fun _ hm => (lemma11 hd₃ hm).2⟩

end UnitriangularModularDiameter
