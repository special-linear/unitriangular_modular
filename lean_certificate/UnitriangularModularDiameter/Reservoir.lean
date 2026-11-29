module

public import UnitriangularModularDiameter.Selectors
public import Mathlib.Basic.Real.Basic

/-! # Covering U₃ and the reservoir inventories (§1.2–§1.3) -/

@[expose] public section

namespace UnitriangularModularDiameter

set_option autoImplicit false

variable {d m : ℕ}

abbrev ReservoirParameters (d m : ℕ) := Roots d 3 → ZMod m

/-- Each occurrence is indexed by its target root and is anchored at its row.
The selector parameters are all residues, represented in the paper by 0 through m - 1. -/
structure Reservoir (d m : ℕ) where
  family : Roots d 3 → ZMod m → Word d
  isSelector : ∀ r, IsPositiveSelector r.triple.root id (family r)
  supported : ∀ r u, (family r u).SupportedOn r.triple.colors

/-- Signs are fixed across parameters and independent across occurrences and colors. -/
structure ReservoirSigns (d : ℕ) where
  selector : Roots d 3 → Fin d → ℤˣ
  connector : Fin (d + 1) → Fin d → ℤˣ

def ReservoirSigns.positive (d : ℕ) : ReservoirSigns d :=
  ⟨fun _ _ => 1, fun _ _ => 1⟩

def connectorColors (j : Fin (d + 1)) : Finset (Fin d) :=
  Finset.univ.filter fun c => 3 ≤ c.val ∧ c.val < j.val

/-- Cⱼ runs through its colors in descending order. -/
def connectorWord (j : Fin (d + 1)) (signs : Fin d → ℤˣ) : Word d :=
  ((List.finRange d).reverse.filter fun c => c ∈ connectorColors j).map
    fun c => (c, signs c)

def columnRoots (j : Fin (d + 1)) : List (Roots d 3) :=
  (List.finRange (d + 1)).filterMap fun i =>
    if h : i.val + 3 ≤ j.val then
      some ⟨⟨(i, j), by change i.val < j.val; omega⟩, by
        change 3 ≤ j.val - i.val
        omega⟩
    else none

/-- Each column starts with its Cⱼ block, followed by the selectors in increasing row order. -/
def reservoirBlocks (d : ℕ) : List (Fin (d + 1) ⊕ Roots d 3) :=
  (List.finRange (d + 1)).flatMap fun j =>
    if 3 ≤ j.val then Sum.inl j :: (columnRoots j).map Sum.inr else []

def Reservoir.block (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) : Fin (d + 1) ⊕ Roots d 3 → Word d
  | .inl j => connectorWord j (signs.connector j)
  | .inr r => (R.family r (u r)).changeSigns (signs.selector r)

def Reservoir.word (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) : Word d :=
  (reservoirBlocks d).flatMap (R.block signs u)

def Reservoir.baselinePrefix (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) : Word d :=
  ((reservoirBlocks d).takeWhile fun block => block ≠ Sum.inr r).flatMap (R.block signs 0)

def Reservoir.difference (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) : Unitriangular d m :=
  (R.word signs u).eval m * ((R.word signs 0).eval m)⁻¹

theorem connector_matrix (j : Fin (d + 1)) (signs : Fin d → ℤˣ) :
    matrix ((connectorWord j signs).eval m) =
      1 + ∑ c ∈ connectorColors j,
        Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m) := by
  sorry

theorem connector_inverse_matrix (j : Fin (d + 1)) (signs : Fin d → ℤˣ) (_hj : 3 ≤ j.val) :
    let Z : SquareMatrix d m := ∑ c ∈ connectorColors j,
      Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m)
    matrix (((connectorWord j signs).eval m)⁻¹) =
      ∑ k ∈ Finset.range (j.val - 3 + 1), (-Z) ^ k := by
  sorry

theorem connector_inverse_entry (i j : Fin (d + 1)) (signs : Fin d → ℤˣ)
    (_hi : 3 ≤ i.val) (_hij : i ≤ j) :
    matrix (((connectorWord j signs).eval m)⁻¹) i j =
      (-1 : ZMod m) ^ (j.val - i.val) *
        ∏ c ∈ Finset.univ.filter (fun c : Fin d => i.val ≤ c.val ∧ c.val < j.val),
          ((signs c : ℤ) : ZMod m) := by
  sorry

/-- Lemma 3. List products retain the order of the blocks. -/
theorem lemma3 {G : Type*} [Group G] {s : ℕ} (B Q : Fin s → G) :
    (List.ofFn B).prod * (List.ofFn Q).prod⁻¹ =
      (List.ofFn fun r =>
        let baseline := ((List.ofFn Q).take r.val).prod
        baseline * (B r * (Q r)⁻¹) * baseline⁻¹).prod := by
  sorry

/-- The conjugated matrix unit Vⱼᵢ in Equation (1). -/
def Reservoir.conjugatedMatrixUnit (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) : SquareMatrix d m :=
  let g := (R.baselinePrefix signs r).eval m
  matrix g * Matrix.single r.val.row r.triple.root.col 1 * matrix g⁻¹

theorem conjugatedMatrixUnit_entry (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (i j : Fin (d + 1)) :
    let g := (R.baselinePrefix signs r).eval m
    R.conjugatedMatrixUnit signs r i j = matrix g i r.val.row * matrix g⁻¹ r.triple.root.col j := by
  sorry

theorem reservoir_conjugated_transvection (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (a : ZMod m) :
    let g := (R.baselinePrefix signs r).eval m
    let Y := g * rootElement r.triple.root a * g⁻¹
    matrix Y = 1 + a • R.conjugatedMatrixUnit signs r ∧ Y ∈ heightSubgroup d m 3 := by
  sorry

/-- Equation (1) for the positive reservoir. -/
theorem reservoir_difference_product (R : Reservoir d m) (u : ReservoirParameters d m) :
    matrix (R.difference (ReservoirSigns.positive d) u) =
      ((reservoirBlocks d).filterMap fun
        | .inl _ => none
        | .inr r => some (1 + u r • R.conjugatedMatrixUnit (ReservoirSigns.positive d) r)).prod := by
  sorry

theorem conjugatedMatrixUnit_support (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (i j : Fin (d + 1)) (_hne : R.conjugatedMatrixUnit signs r i j ≠ 0) :
    i ≤ r.val.row ∧ j ≤ r.val.col ∧ i.val + 3 ≤ j.val := by
  sorry

theorem conjugatedMatrixUnit_pivot (R : Reservoir d m) (r : Roots d 3) :
    R.conjugatedMatrixUnit (ReservoirSigns.positive d) r r.val.row r.val.col =
      (-1 : ZMod m) ^ (r.val.height - 3) := by
  sorry

theorem conjugatedMatrixUnit_signed_pivot (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) :
    IsUnit (R.conjugatedMatrixUnit signs r r.val.row r.val.col) := by
  sorry

/-- Lemma 4. The range is exactly U₃, including membership of every difference. -/
theorem lemma4 (R : Reservoir d m) (_hm : 0 < m) :
    Set.range (R.difference (ReservoirSigns.positive d)) =
      (heightSubgroup d m 3 : Set (Unitriangular d m)) := by
  sorry

/-- Remark 3. The reservoir parameterization is bijective onto U₃. -/
theorem remark3 (R : Reservoir d m) (_hm : 0 < m) :
    Set.BijOn (R.difference (ReservoirSigns.positive d)) Set.univ
      (heightSubgroup d m 3 : Set (Unitriangular d m)) := by
  sorry

/-- H_c, the inventory of the positive baseline. -/
def Reservoir.inventory (R : Reservoir d m) (c : Fin d) : ℕ :=
  (R.word (ReservoirSigns.positive d) 0).literalInventory c

def connectorInventory (c : Fin d) : ℕ :=
  if 3 ≤ c.val then d - c.val else 0

/-- b_c, the largest unsigned contribution of any one sign choice at color c. -/
def Reservoir.maxSignWeight (R : Reservoir d m) (c : Fin d) : ℕ :=
  max (if 3 ≤ c.val then 1 else 0)
    (Finset.univ.sup fun r : Roots d 3 => (R.family r 0).literalInventory c)

theorem reservoir_inventory_formula (R : Reservoir d m) (c : Fin d) :
    R.inventory c =
      connectorInventory c + ∑ r : Roots d 3, (R.family r 0).literalInventory c := by
  sorry

theorem reservoir_rank_two_exists : Nonempty (Reservoir 2 m) := by
  sorry

theorem reservoir_rank_two_empty (R : Reservoir 2 m) (signs : ReservoirSigns 2)
    (u : ReservoirParameters 2 m) :
    R.word signs u = [] ∧ R.inventory = 0 ∧ R.maxSignWeight = 0 := by
  sorry

/-- Corollary 2. Sign choices preserve common inventories and coverage of U₃. -/
theorem corollary2 (R : Reservoir d m) (_hm : 0 < m) (signs : ReservoirSigns d) :
    (∀ u, (R.word signs u).literalInventory = R.inventory ∧
      (R.word signs u).netInventory = (R.word signs 0).netInventory) ∧
    Set.range (R.difference signs) = (heightSubgroup d m 3 : Set (Unitriangular d m)) := by
  sorry

theorem reservoir_difference_inventory (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) (c : Fin d) :
    ((R.word signs u) ++ (R.word signs 0).inverse).literalInventory c =
      2 * R.inventory c := by
  sorry

/-- Lemma 6. The sum and finite supremum are both zero when there are no weights. -/
theorem lemma6 {s : ℕ} (w : Fin s → ℕ) (_hw : ∀ r, 0 < w r) (z : ℝ)
    (_hz : z ∈ Set.Icc (-((∑ r, w r : ℕ) : ℝ)) ((∑ r, w r : ℕ) : ℝ)) :
    ∃ signs : Fin s → ℤˣ,
      |z - ∑ r, ((signs r : ℤ) : ℝ) * (w r : ℝ)| ≤ (Finset.univ.sup w : ℕ) := by
  sorry

theorem reservoir_sign_approximation (R : Reservoir d m) (z : Fin d → ℤ)
    (_hz : ∀ c, (z c).natAbs ≤ R.inventory c) :
    ∃ signs : ReservoirSigns d, ∀ c,
      (z c - (R.word signs 0).netInventory c).natAbs ≤ R.maxSignWeight c := by
  sorry

/-- The number ρᵢ of selector occurrences on the triple starting at i. -/
def Triple.selectorCount (t : Triple d) : ℕ := d - t.val.val - 2

/-- The variables zᵢᵥ, extended by zero outside P₃. -/
abbrev Allocation (d : ℕ) := Triple d → InventoryVector → ℕ

/-- Equation (2). The sum of the choices at each triple is ρᵢ. -/
def ValidAllocation (M : ℕ) (z : Allocation d) : Prop :=
  (∀ t v, v ∉ paretoInventories M → z t v = 0) ∧
  ∀ t, ∑ v ∈ paretoInventories M, z t v = t.selectorCount

/-- Equations (3)–(5). The contribution of a triple is zero off its three colors. -/
def allocationInventory (M : ℕ) (z : Allocation d) (c : Fin d) : ℕ :=
  connectorInventory c +
    ∑ t : Triple d, ∑ v ∈ paretoInventories M, z t v * t.inventory v c

/-- Equation (6). A vector contributes only if it is used at that triple. -/
def allocationMaxSignWeight (M : ℕ) (z : Allocation d) (c : Fin d) : ℕ :=
  max (if 3 ≤ c.val then 1 else 0)
    (Finset.univ.sup fun t : Triple d =>
      (paretoInventories M).sup fun v => if 0 < z t v then t.inventory v c else 0)

def Reservoir.selectorInventory (R : Reservoir d m) (r : Roots d 3) : InventoryVector :=
  fun k => (R.family r 0).literalInventory (r.triple.color k)

def Reservoir.UsesParetoInventories (R : Reservoir d m) : Prop :=
  ∀ r, R.selectorInventory r ∈ paretoInventories (m - 1)

def Reservoir.allocation (R : Reservoir d m) : Allocation d :=
  fun t v => (Finset.univ.filter fun r : Roots d 3 =>
    r.triple = t ∧ R.selectorInventory r = v).card

theorem reservoir_allocation_formulas (R : Reservoir d m) (_hR : R.UsesParetoInventories) :
    ValidAllocation (m - 1) R.allocation ∧
    R.inventory = allocationInventory (m - 1) R.allocation ∧
    R.maxSignWeight = allocationMaxSignWeight (m - 1) R.allocation := by
  sorry

theorem reservoir_of_allocation (_hm : 2 ≤ m) (z : Allocation d)
    (_hz : ValidAllocation (m - 1) z) :
    ∃ R : Reservoir d m, R.UsesParetoInventories ∧ R.allocation = z := by
  sorry

end UnitriangularModularDiameter
