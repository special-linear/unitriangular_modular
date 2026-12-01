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

def columnRoot (j i : Fin (d + 1)) : Option (Roots d 3) :=
  if h : i.val + 3 ≤ j.val then
    some ⟨⟨(i, j), by change i.val < j.val; omega⟩, by
      change 3 ≤ j.val - i.val
      omega⟩
  else none

def columnRoots (j : Fin (d + 1)) : List (Roots d 3) :=
  (List.finRange (d + 1)).filterMap (columnRoot j)

def reservoirColumn (j : Fin (d + 1)) : List (Fin (d + 1) ⊕ Roots d 3) :=
  if 3 ≤ j.val then Sum.inl j :: (columnRoots j).map Sum.inr else []

/-- Each column starts with its Cⱼ block, followed by the selectors in increasing row order. -/
def reservoirBlocks (d : ℕ) : List (Fin (d + 1) ⊕ Roots d 3) :=
  (List.finRange (d + 1)).flatMap reservoirColumn

private theorem columnRoot_indices {j i : Fin (d + 1)} {r : Roots d 3}
    (h : columnRoot j i = some r) : r.val.row = i ∧ r.val.col = j := by
  unfold columnRoot at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl⟩
  · simp at h

private theorem columnRoot_self (r : Roots d 3) :
    columnRoot r.val.col r.val.row = some r := by
  have hr : r.val.row.val + 3 ≤ r.val.col.val := by
    have h := r.property
    change 3 ≤ r.val.col.val - r.val.row.val at h
    omega
  unfold columnRoot
  rw [dite_eq_left hr]

private theorem columnRoots_col {j : Fin (d + 1)} {r : Roots d 3} (hr : r ∈ columnRoots j) :
    r.val.col = j := by
  unfold columnRoots at hr
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hr
  exact (columnRoot_indices hi).2

private theorem columnRoots_nodup (j : Fin (d + 1)) : (columnRoots j).Nodup := by
  unfold columnRoots
  apply List.Nodup.filterMap ?_ (List.nodup_finRange _)
  intro i i' r hr hr'
  change columnRoot j i = some r at hr
  change columnRoot j i' = some r at hr'
  exact (columnRoot_indices hr).1.symm.trans (columnRoot_indices hr').1

private def blockColumn (b : Fin (d + 1) ⊕ Roots d 3) : Fin (d + 1) :=
  Sum.elim id (fun r => r.val.col) b

private theorem reservoirColumn_col (j : Fin (d + 1)) (b) (hb : b ∈ reservoirColumn j) :
    blockColumn b = j := by
  unfold reservoirColumn at hb
  split at hb
  · simp only [List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨r, hr, rfl⟩
    · rfl
    · exact columnRoots_col hr
  · simp at hb

private theorem reservoirBlocks_nodup (d : ℕ) : (reservoirBlocks d).Nodup := by
  unfold reservoirBlocks
  refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
  · unfold reservoirColumn
    split
    · exact List.nodup_cons.mpr ⟨by simp, (columnRoots_nodup j).map Sum.inr_injective⟩
    · exact List.nodup_nil
  · refine (List.nodup_finRange _).imp ?_
    intro j j' hj b hb hb'
    exact hj ((reservoirColumn_col j b hb).symm.trans (reservoirColumn_col j' b hb'))

private theorem finRange_split_at {n : ℕ} (a : Fin n) :
    List.finRange n = (List.finRange n).take a.val ++ a :: (List.finRange n).drop (a.val + 1) := by
  have ha : a.val < (List.finRange n).length := by simp
  have hget : (List.finRange n)[a.val] = a := by
    apply Fin.ext
    simp
  have h := List.take_append_drop a.val (List.finRange n)
  rw [List.drop_eq_getElem_cons ha, hget] at h
  exact h.symm

private theorem finRange_mem_take_lt {n k : ℕ} {a : Fin n}
    (ha : a ∈ (List.finRange n).take k) : a.val < k := by
  obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp ha
  have hval := congrArg Fin.val he
  rw [List.getElem_finRange, Fin.val_cast] at hval
  exact hval ▸ (lt_of_lt_of_le hi (min_le_left _ _))

private def earlierColumns (j : Fin (d + 1)) : List (Fin (d + 1) ⊕ Roots d 3) :=
  ((List.finRange (d + 1)).take j.val).flatMap reservoirColumn

private def earlierRows (r : Roots d 3) : List (Roots d 3) :=
  ((List.finRange (d + 1)).take r.val.row.val).filterMap (columnRoot r.val.col)

private theorem earlierColumns_col_lt (j : Fin (d + 1)) {b} (hb : b ∈ earlierColumns j) :
    (blockColumn b).val < j.val := by
  obtain ⟨k, hk, hbk⟩ := List.mem_flatMap.mp hb
  rw [reservoirColumn_col k b hbk]
  exact finRange_mem_take_lt hk

private theorem earlierRows_indices (r : Roots d 3) {s} (hs : s ∈ earlierRows r) :
    s.val.row.val < r.val.row.val ∧ s.val.col = r.val.col := by
  obtain ⟨i, hi, hroot⟩ := List.mem_filterMap.mp hs
  obtain ⟨hrow, hcol⟩ := columnRoot_indices hroot
  exact ⟨hrow.symm ▸ finRange_mem_take_lt hi, hcol⟩

private theorem takeWhile_ne_append {α : Type*} [DecidableEq α] (L K : List α) (a : α)
    (ha : a ∉ L) :
    (L ++ K).takeWhile (fun b => decide (b ≠ a)) =
      L ++ K.takeWhile (fun b => decide (b ≠ a)) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have hb : b ≠ a := fun h => ha (List.mem_cons.mpr (Or.inl h.symm))
    have hL : a ∉ L := fun h => ha (List.mem_cons_of_mem _ h)
    rw [List.cons_append, List.takeWhile_cons, show decide (b ≠ a) = true from decide_eq_true hb]
    change b :: (L ++ K).takeWhile (fun x => decide (x ≠ a)) =
      b :: (L ++ K.takeWhile (fun x => decide (x ≠ a)))
    rw [ih hL]

private theorem baselineBlocks_split (r : Roots d 3) :
    (reservoirBlocks d).takeWhile (fun b => decide (b ≠ Sum.inr r)) =
      earlierColumns r.val.col ++ Sum.inl r.val.col :: (earlierRows r).map Sum.inr := by
  let j := r.val.col
  let columnsAfter := ((List.finRange (d + 1)).drop (j.val + 1)).flatMap reservoirColumn
  let rowsAfter := ((List.finRange (d + 1)).drop (r.val.row.val + 1)).filterMap (columnRoot j)
  have hcolumns : reservoirBlocks d = earlierColumns j ++ (reservoirColumn j ++ columnsAfter) := by
    simpa only [reservoirBlocks, earlierColumns, columnsAfter, List.flatMap_append, List.flatMap_cons]
      using congrArg (List.flatMap reservoirColumn) (finRange_split_at j)
  have hrows : columnRoots j = earlierRows r ++ r :: rowsAfter := by
    simpa only [columnRoots, earlierRows, rowsAfter, List.filterMap_append, List.filterMap_cons,
      show columnRoot j r.val.row = some r from columnRoot_self r] using
        congrArg (List.filterMap (columnRoot j)) (finRange_split_at r.val.row)
  have hj : 3 ≤ j.val := by
    have h := r.property
    change 3 ≤ j.val - r.val.row.val at h
    omega
  have hcolumn : reservoirColumn j ++ columnsAfter =
      (Sum.inl j :: (earlierRows r).map Sum.inr) ++
        Sum.inr r :: (rowsAfter.map Sum.inr ++ columnsAfter) := by
    rw [reservoirColumn, ite_eq_left hj, hrows]
    simp
  have hbefore : Sum.inr r ∉ earlierColumns j := by
    intro h
    exact (lt_irrefl j.val) (earlierColumns_col_lt j h)
  have hbeforeRows : Sum.inr r ∉ Sum.inl j :: (earlierRows r).map Sum.inr := by
    intro h
    simp only [List.mem_cons, List.mem_map, Sum.inr.injEq, Sum.inr_ne_inl, false_or] at h
    obtain ⟨s, hs, hEq⟩ := h
    have hrow := (earlierRows_indices r hs).1
    rw [hEq] at hrow
    exact (lt_irrefl r.val.row.val) hrow
  rw [hcolumns, hcolumn, takeWhile_ne_append _ _ _ hbefore, takeWhile_ne_append _ _ _ hbeforeRows]
  simp [j]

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

/-- Lemma 3. List products retain the order of the blocks. -/
theorem lemma3 {G : Type*} [Group G] {s : ℕ} (B Q : Fin s → G) :
    (List.ofFn B).prod * (List.ofFn Q).prod⁻¹ =
      (List.ofFn fun r =>
        let baseline := ((List.ofFn Q).take r.val).prod
        baseline * (B r * (Q r)⁻¹) * baseline⁻¹).prod := by
  induction s with
  | zero => simp
  | succ s ih =>
    let tailB (i : Fin s) := B i.succ
    let tailQ (i : Fin s) := Q i.succ
    let D (i : Fin (s + 1)) :=
      let g := ((List.ofFn Q).take i.val).prod
      g * (B i * (Q i)⁻¹) * g⁻¹
    let tailD (i : Fin s) :=
      let g := ((List.ofFn tailQ).take i.val).prod
      g * (tailB i * (tailQ i)⁻¹) * g⁻¹
    let conj := MulAut.conj (Q 0)
    have hhead : D 0 = B 0 * (Q 0)⁻¹ := by simp [D]
    have hprefix (i : Fin s) :
        ((List.ofFn Q).take i.succ.val).prod =
          Q 0 * ((List.ofFn tailQ).take i.val).prod := by
      simp [List.ofFn_succ, tailQ]
    have htail (i : Fin s) : D i.succ = conj (tailD i) := by
      dsimp only [D, tailD, tailB, tailQ, conj]
      rw [hprefix, MulAut.conj_apply, mul_inv_rev]
      simp only [tailQ, mul_assoc]
    have hprod :
        (List.ofFn fun i : Fin s => D i.succ).prod = conj (List.ofFn tailD).prod := by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg List.prod (congrArg List.ofFn (funext htail))
    have hinduction :
        (List.ofFn tailB).prod * (List.ofFn tailQ).prod⁻¹ = (List.ofFn tailD).prod := ih tailB tailQ
    change (List.ofFn B).prod * (List.ofFn Q).prod⁻¹ = (List.ofFn D).prod
    calc
      _ = (B 0 * (Q 0)⁻¹) * conj ((List.ofFn tailB).prod * (List.ofFn tailQ).prod⁻¹) := by
        simp only [List.ofFn_succ, List.prod_cons]
        dsimp only [conj, tailB, tailQ]
        rw [MulAut.conj_apply, mul_inv_rev]
        group
      _ = (B 0 * (Q 0)⁻¹) * (List.ofFn fun i => D i.succ).prod := by
        rw [hinduction, ← hprod]
      _ = _ := by rw [List.ofFn_succ, List.prod_cons, hhead]

/-- The conjugated matrix unit Vⱼᵢ in Equation (1). -/
def Reservoir.conjugatedMatrixUnit (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) : SquareMatrix d m :=
  let g := (R.baselinePrefix signs r).eval m
  matrix g * Matrix.single r.val.row r.triple.root.col 1 * matrix g⁻¹

theorem conjugatedMatrixUnit_entry (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (i j : Fin (d + 1)) :
    let g := (R.baselinePrefix signs r).eval m
    R.conjugatedMatrixUnit signs r i j = matrix g i r.val.row * matrix g⁻¹ r.triple.root.col j := by
  let g := (R.baselinePrefix signs r).eval m
  change (matrix g * Matrix.single r.val.row r.triple.root.col 1 * matrix g⁻¹ : SquareMatrix d m) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single r.triple.root.col]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (c := (1 : ZMod m)) r.val.row r.triple.root.col i k hk
      (matrix g), zero_mul]
  · simp

private def conjugatedTransvection (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (a : ZMod m) : Unitriangular d m :=
  let g := (R.baselinePrefix signs r).eval m
  g * rootElement r.triple.root a * g⁻¹

private theorem conjugatedTransvection_matrix (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (a : ZMod m) :
    matrix (conjugatedTransvection R signs r a) = 1 + a • R.conjugatedMatrixUnit signs r := by
  let g := (R.baselinePrefix signs r).eval m
  have hsingle : a • Matrix.single r.val.row r.triple.root.col (1 : ZMod m) =
      Matrix.single r.val.row r.triple.root.col a := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hinv : matrix g * matrix g⁻¹ = 1 := by
    change matrix (g * g⁻¹) = 1
    rw [mul_inv_cancel]
    rfl
  change matrix g * Matrix.transvection r.val.row r.triple.root.col a * matrix g⁻¹ = _
  rw [Matrix.transvection, ← hsingle, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, hinv]
  rfl

theorem reservoir_conjugated_transvection (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (a : ZMod m) :
    let g := (R.baselinePrefix signs r).eval m
    let Y := g * rootElement r.triple.root a * g⁻¹
    matrix Y = 1 + a • R.conjugatedMatrixUnit signs r ∧ Y ∈ heightSubgroup d m 3 := by
  refine ⟨conjugatedTransvection_matrix R signs r a, ?_⟩
  let t : Roots d 3 := ⟨r.triple.root, by
    change 3 ≤ r.val.row.val + 2 + 1 - r.val.row.val
    omega⟩
  have ht : rootElement r.triple.root a ∈ heightSubgroup d m 3 :=
    Subgroup.subset_closure (Set.mem_range_self (t, a))
  exact (heightSubgroup_normal (d := d) (m := m) 3).conj_mem _ ht
    ((R.baselinePrefix signs r).eval m)

private theorem eval_flatMap {α : Type*} (L : List α) (W : α → Word d) :
    Word.eval (L.flatMap W) m = (L.map fun b => (W b).eval m).prod := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [List.flatMap_cons, Word.eval_append, List.map_cons, List.prod_cons, ih]

private theorem takeWhile_before_get {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (i : Fin L.length) :
    L.takeWhile (fun b => decide (b ≠ L.get i)) = L.take i.val := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a L ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · obtain ⟨ha, hL⟩ := List.nodup_cons.mp hL
      have hne : a ≠ L.get j := by
        intro heq
        exact ha (heq.symm ▸ List.get_mem L j)
      change (a :: L).takeWhile (fun b => decide (b ≠ L.get j)) = (a :: L).take (j.val + 1)
      have htest : decide (a ≠ L.get j) = true := decide_eq_true hne
      rw [List.takeWhile_cons, htest, List.take_succ_cons]
      change a :: L.takeWhile (fun b => decide (b ≠ L.get j)) = a :: L.take j.val
      rw [ih hL j]

private theorem reservoir_difference_group_product (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) :
    R.difference signs u =
      ((reservoirBlocks d).filterMap fun
        | .inl _ => none
        | .inr r => some (conjugatedTransvection R signs r
            (((r.triple.root.signMultiplier (signs.selector r) : ℤ) : ZMod m) * u r))).prod := by
  let blocks := reservoirBlocks d
  let values (v : ReservoirParameters d m) (i : Fin blocks.length) :=
    (R.block signs v (blocks.get i)).eval m
  let F : Fin (d + 1) ⊕ Roots d 3 → Option (Unitriangular d m) := fun b =>
    match b with
    | .inl _ => none
    | .inr r => some (conjugatedTransvection R signs r
        (((r.triple.root.signMultiplier (signs.selector r) : ℤ) : ZMod m) * u r))
  have hmap (v : ReservoirParameters d m) :
      List.ofFn (values v) = blocks.map (fun b => (R.block signs v b).eval m) := by
    simpa only [values, List.get_eq_getElem] using
      List.ofFn_getElem_eq_map blocks (fun b => (R.block signs v b).eval m)
  have hword (v : ReservoirParameters d m) :
      (R.word signs v).eval m = (List.ofFn (values v)).prod := by
    rw [Reservoir.word, eval_flatMap, hmap]
  have hbaseline (i : Fin blocks.length) :
      ((List.ofFn (values 0)).take i.val).prod =
        Word.eval ((blocks.take i.val).flatMap (R.block signs 0)) m := by
    rw [hmap, ← List.map_take, eval_flatMap]
  have hfactor (i : Fin blocks.length) :
      let g := ((List.ofFn (values 0)).take i.val).prod
      g * (values u i * (values 0 i)⁻¹) * g⁻¹ = (F (blocks.get i)).getD 1 := by
    dsimp only
    rw [hbaseline]
    cases hblock : blocks.get i with
    | inl j =>
      simp only [values, hblock, Reservoir.block, F, Option.getD_none, mul_inv_cancel, mul_one]
    | inr r =>
      have hprefix : (blocks.take i.val).flatMap (R.block signs 0) = R.baselinePrefix signs r := by
        change _ = (blocks.takeWhile (fun b => decide (b ≠ Sum.inr r))).flatMap (R.block signs 0)
        rw [← hblock, takeWhile_before_get blocks (reservoirBlocks_nodup d) i]
      have hdisplace : values u i * (values 0 i)⁻¹ =
          rootElement r.triple.root (((r.triple.root.signMultiplier (signs.selector r) : ℤ) : ZMod m) *
            u r) := by
        simp only [values, hblock, Reservoir.block]
        exact ((lemma5 r.triple.root id (R.family r) (R.isSelector r) (signs.selector r)).1).displacement
          (u r)
      rw [hprefix, hdisplace]
      rfl
  have hproduct (L : List (Fin (d + 1) ⊕ Roots d 3)) :
      (L.map (fun b => (F b).getD 1)).prod = (L.filterMap F).prod := by
    induction L with
    | nil => rfl
    | cons b L ih => cases hb : F b <;> simp [hb, ih]
  change R.difference signs u = (blocks.filterMap F).prod
  calc
    _ = (List.ofFn (values u)).prod * (List.ofFn (values 0)).prod⁻¹ := by
      rw [Reservoir.difference, hword, hword]
    _ = (List.ofFn (fun i => (F (blocks.get i)).getD 1)).prod :=
      (lemma3 (values u) (values 0)).trans
        (congrArg List.prod (congrArg List.ofFn (funext hfactor)))
    _ = (blocks.map fun b => (F b).getD 1).prod := by
      apply congrArg List.prod
      simpa only [List.get_eq_getElem] using
        List.ofFn_getElem_eq_map blocks (fun b => (F b).getD (1 : Unitriangular d m))
    _ = _ := hproduct blocks

/-- Equation (1) for the positive reservoir. -/
theorem reservoir_difference_product (R : Reservoir d m) (u : ReservoirParameters d m) :
    matrix (R.difference (ReservoirSigns.positive d) u) =
      ((reservoirBlocks d).filterMap fun
        | .inl _ => none
        | .inr r => some (1 + u r • R.conjugatedMatrixUnit (ReservoirSigns.positive d) r)).prod := by
  let signs := ReservoirSigns.positive d
  let A : Unitriangular d m →* SquareMatrix d m :=
    ⟨⟨matrix, rfl⟩, fun _ _ => rfl⟩
  change A (R.difference signs u) = _
  rw [reservoir_difference_group_product, map_list_prod, List.map_filterMap]
  congr 1
  apply congrArg (fun f => (reservoirBlocks d).filterMap f)
  funext b
  cases b with
  | inl _ => rfl
  | inr r =>
    have hsign : r.triple.root.signMultiplier (signs.selector r) = 1 := by
      simp [Root.signMultiplier, signs, ReservoirSigns.positive]
    simp only [Option.map_some, Option.some.injEq, hsign, Units.val_one,
      Int.cast_one, one_mul]
    exact conjugatedTransvection_matrix R signs r (u r)

private theorem letter_matrix (c : Fin d) (ε : ℤˣ) :
    matrix (generator m c ^ (ε : ℤ)) =
      Matrix.transvection c.castSucc c.succ ((ε : ℤ) : ZMod m) := by
  let r : Root d := ⟨(c.castSucc, c.succ), by
    change c.val < c.val + 1
    omega⟩
  have hr (a : ZMod m) :
      matrix (rootElement r a) = Matrix.transvection c.castSucc c.succ a := rfl
  change matrix (rootElement r 1 ^ (ε : ℤ)) = _
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, zpow_one, Int.cast_one, hr]
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, rootElement_inv,
      Int.cast_neg, Int.cast_one, hr]

private def FixesColumn (g : Unitriangular d m) (j : Fin (d + 1)) : Prop :=
  ∀ i, matrix g i j = (1 : SquareMatrix d m) i j

private def FixesRow (g : Unitriangular d m) (i : Fin (d + 1)) : Prop :=
  ∀ j, matrix g i j = (1 : SquareMatrix d m) i j

private theorem mul_entry_of_fixesColumn (g h : Unitriangular d m) {j : Fin (d + 1)}
    (hh : FixesColumn h j) (i : Fin (d + 1)) : matrix (g * h) i j = matrix g i j := by
  change (matrix g * matrix h) i j = matrix g i j
  calc
    _ = ∑ k, matrix g i k * matrix h k j := Matrix.mul_apply
    _ = ∑ k, matrix g i k * (1 : SquareMatrix d m) k j :=
      Finset.sum_congr rfl fun k _ => congrArg (matrix g i k * ·) (hh k)
    _ = _ := by rw [← Matrix.mul_apply, Matrix.mul_one]

private theorem mul_entry_of_fixesRow (g h : Unitriangular d m) {i : Fin (d + 1)}
    (hg : FixesRow g i) (j : Fin (d + 1)) : matrix (g * h) i j = matrix h i j := by
  change (matrix g * matrix h) i j = matrix h i j
  calc
    _ = ∑ k, matrix g i k * matrix h k j := Matrix.mul_apply
    _ = ∑ k, (1 : SquareMatrix d m) i k * matrix h k j :=
      Finset.sum_congr rfl fun k _ => congrArg (· * matrix h k j) (hg k)
    _ = _ := by rw [← Matrix.mul_apply, Matrix.one_mul]

private theorem fixesColumn_inv {g : Unitriangular d m} {j : Fin (d + 1)}
    (h : FixesColumn g j) : FixesColumn g⁻¹ j := by
  intro i
  have heq := mul_entry_of_fixesColumn g⁻¹ g h i
  rw [inv_mul_cancel] at heq
  exact heq.symm

private theorem fixesRow_inv {g : Unitriangular d m} {i : Fin (d + 1)}
    (h : FixesRow g i) : FixesRow g⁻¹ i := by
  intro j
  have heq := mul_entry_of_fixesRow g g⁻¹ h j
  rw [mul_inv_cancel] at heq
  exact heq.symm

private theorem eval_fixesColumn (W : Word d) (j : Fin (d + 1))
    (hj : ∀ a ∈ W, a.1.succ ≠ j) : FixesColumn (W.eval m) j := by
  induction W with
  | nil => intro i; rfl
  | cons a W ih =>
    have hhead := hj a List.mem_cons_self
    have htail := ih fun b hb => hj b (List.mem_cons_of_mem _ hb)
    intro i
    change matrix (generator m a.1 ^ (a.2 : ℤ) * Word.eval W m) i j = _
    rw [mul_entry_of_fixesColumn _ _ htail, letter_matrix, Matrix.transvection, Matrix.add_apply,
      Matrix.single_apply_of_col_ne _ _ hhead, add_zero]

private theorem eval_fixesRow (W : Word d) (i : Fin (d + 1))
    (hi : ∀ a ∈ W, a.1.castSucc ≠ i) : FixesRow (W.eval m) i := by
  induction W with
  | nil => intro j; rfl
  | cons a W ih =>
    have hhead : FixesRow (generator m a.1 ^ (a.2 : ℤ)) i := by
      intro j
      rw [letter_matrix, Matrix.transvection, Matrix.add_apply,
        Matrix.single_apply_of_row_ne (hi a List.mem_cons_self), add_zero]
    have htail := ih fun b hb => hi b (List.mem_cons_of_mem _ hb)
    intro j
    change matrix (generator m a.1 ^ (a.2 : ℤ) * Word.eval W m) i j = _
    rw [mul_entry_of_fixesRow _ _ hhead]
    exact htail j

private theorem connector_letter_bound (j : Fin (d + 1)) (signs : Fin d → ℤˣ)
    {a : Fin d × ℤˣ} (ha : a ∈ connectorWord j signs) :
    3 ≤ a.1.val ∧ a.1.val < j.val := by
  unfold connectorWord at ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  have hmem : c ∈ connectorColors j := by simpa using (List.mem_filter.mp hc).2
  exact (Finset.mem_filter.mp hmem).2

private theorem connectorWord_succ (c : Fin d) (hc : 3 ≤ c.val) (signs : Fin d → ℤˣ) :
    connectorWord c.succ signs = (c, signs c) :: connectorWord c.castSucc signs := by
  let lower := (List.finRange d).take c.val
  let upper := (List.finRange d).drop (c.val + 1)
  have hsplit : (List.finRange d).reverse = upper.reverse ++ c :: lower.reverse := by
    simpa [lower, upper, List.reverse_append, List.reverse_cons, List.append_assoc] using
      congrArg List.reverse (finRange_split_at c)
  have hupper {a : Fin d} (ha : a ∈ upper.reverse) : c.val < a.val := by
    have hmem : a ∈ upper := by simpa only [List.mem_reverse] using ha
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
    have heVal := congrArg Fin.val he
    simp only [upper, List.getElem_drop, List.getElem_finRange, Fin.val_cast] at heVal
    omega
  have hup (j : Fin (d + 1)) (hj : j.val ≤ c.val + 1) :
      upper.reverse.filter (fun a => decide (a ∈ connectorColors j)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha h
    have hmem : a ∈ connectorColors j := by simpa using h
    have hlt := (Finset.mem_filter.mp hmem).2.2
    have hgt := hupper ha
    omega
  have hlo : lower.reverse.filter (fun a => decide (a ∈ connectorColors c.succ)) =
      lower.reverse.filter (fun a => decide (a ∈ connectorColors c.castSucc)) := by
    apply List.filter_congr
    intro a ha
    have hlt : a < c := finRange_mem_take_lt (by simpa only [List.mem_reverse] using ha)
    simp [connectorColors, hlt, hlt.le]
  have hmem : c ∈ connectorColors c.succ := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, Nat.lt_succ_self _⟩
  have hnot : c ∉ connectorColors c.castSucc := by
    intro h
    exact (lt_irrefl c.val) (Finset.mem_filter.mp h).2.2
  have hcast : c.castSucc.val ≤ c.val + 1 := by change c.val ≤ c.val + 1; omega
  simp [connectorWord, hsplit, hup c.succ le_rfl, hup c.castSucc hcast, hmem, hnot, hlo]

private theorem inverse_letter_matrix (c : Fin d) (ε : ℤˣ) :
    matrix ((generator m c ^ (ε : ℤ))⁻¹) =
      Matrix.transvection c.castSucc c.succ (-((ε : ℤ) : ZMod m)) := by
  rw [← zpow_neg, ← Units.val_neg, letter_matrix, Units.val_neg, Int.cast_neg]

private theorem connectorColors_empty (j : Fin (d + 1)) (hj : j.val ≤ 3) :
    connectorColors j = ∅ := by
  ext c
  simp only [connectorColors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  omega

private theorem connectorColors_succ (c : Fin d) (hc : 3 ≤ c.val) :
    connectorColors c.succ = insert c (connectorColors c.castSucc) := by
  ext a
  simp only [connectorColors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    ← Fin.val_inj]
  change (3 ≤ a.val ∧ a.val < c.val + 1) ↔ a.val = c.val ∨ (3 ≤ a.val ∧ a.val < c.val)
  omega

private theorem connector_succ_matrix_update (c : Fin d) (signs : Fin d → ℤˣ) :
    let g := (connectorWord c.castSucc signs).eval m
    Matrix.transvection c.castSucc c.succ ((signs c : ℤ) : ZMod m) * matrix g =
      matrix g + Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m) := by
  let g := (connectorWord c.castSucc signs).eval m
  have hrow : FixesRow g c.succ := by
    apply eval_fixesRow
    intro a ha he
    have hlt := (connector_letter_bound _ _ ha).2
    have hval := congrArg Fin.val he
    change a.1.val = c.val + 1 at hval
    change a.1.val < c.val at hlt
    omega
  apply Matrix.ext
  intro i j
  by_cases hi : i = c.castSucc
  · subst i
    rw [Matrix.transvection_mul_apply_same, Matrix.add_apply, hrow j]
    by_cases hj : j = c.succ
    · subst j
      rw [Matrix.one_apply_eq, mul_one, Matrix.single_apply_same]
    · rw [Matrix.one_apply_ne (Ne.symm hj), mul_zero,
        Matrix.single_apply_of_col_ne _ _ (Ne.symm hj)]
  · rw [Matrix.transvection_mul_apply_of_ne (i := c.castSucc) (j := c.succ) i j hi _ _,
      Matrix.add_apply, Matrix.single_apply_of_row_ne (Ne.symm hi), add_zero]

theorem connector_matrix (j : Fin (d + 1)) (signs : Fin d → ℤˣ) :
    matrix ((connectorWord j signs).eval m) =
      1 + ∑ c ∈ connectorColors j,
        Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m) := by
  let Z (j : Fin (d + 1)) : SquareMatrix d m :=
    ∑ c ∈ connectorColors j, Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m)
  have hbase (j : Fin (d + 1)) (hj : j.val ≤ 3) :
      matrix ((connectorWord j signs).eval m) = 1 + Z j := by
    simp [connectorWord, connectorColors_empty j hj, Z, Word.eval, matrix]
  have hstep (n : ℕ) : ∀ (j : Fin (d + 1)), j.val = n →
      matrix ((connectorWord j signs).eval m) = 1 + Z j := by
    induction n with
    | zero =>
      intro j hj
      exact hbase j (by omega)
    | succ n ih =>
      intro j hj
      by_cases hsmall : j.val ≤ 3
      · exact hbase j hsmall
      · let c : Fin d := ⟨n, by have := j.isLt; omega⟩
        have hc : 3 ≤ c.val := by change 3 ≤ n; omega
        have hjc : j = c.succ := Fin.ext hj
        have hcNot : c ∉ connectorColors c.castSucc := by
          intro h
          exact (lt_irrefl c.val) (Finset.mem_filter.mp h).2.2
        rw [hjc, connectorWord_succ c hc signs]
        change (matrix (generator m c ^ (signs c : ℤ)) *
          matrix ((connectorWord c.castSucc signs).eval m) : SquareMatrix d m) = _
        rw [letter_matrix, connector_succ_matrix_update, ih c.castSucc rfl]
        simp only [Z, connectorColors_succ c hc, Finset.sum_insert hcNot]
        abel
  exact hstep j.val j rfl

private theorem connectorSum_nonzero (j : Fin (d + 1)) (signs : Fin d → ℤˣ)
    (i k : Fin (d + 1))
    (hne : (∑ c ∈ connectorColors j,
      Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m) : SquareMatrix d m) i k ≠ 0) :
    3 ≤ i.val ∧ k.val = i.val + 1 ∧ k.val ≤ j.val := by
  have hsome : ∃ c ∈ connectorColors j,
      Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m) i k ≠ 0 := by
    by_contra! h
    apply hne
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero h
  obtain ⟨c, hc, hentry⟩ := hsome
  have hpos : c.castSucc = i ∧ c.succ = k := by
    by_contra hn
    exact hentry (Matrix.single_apply_of_ne _ _ _ _ _ hn)
  have hi := congrArg Fin.val hpos.1
  have hk := congrArg Fin.val hpos.2
  change c.val = i.val at hi
  change c.val + 1 = k.val at hk
  obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hc).2
  omega

theorem connector_inverse_matrix (j : Fin (d + 1)) (signs : Fin d → ℤˣ) (_hj : 3 ≤ j.val) :
    let Z : SquareMatrix d m := ∑ c ∈ connectorColors j,
      Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m)
    matrix (((connectorWord j signs).eval m)⁻¹) =
      ∑ k ∈ Finset.range (j.val - 3 + 1), (-Z) ^ k := by
  let Z : SquareMatrix d m := ∑ c ∈ connectorColors j,
    Matrix.single c.castSucc c.succ ((signs c : ℤ) : ZMod m)
  let X := -Z
  let n := j.val - 3 + 1
  let S := ∑ k ∈ Finset.range n, X ^ k
  let g := (connectorWord j signs).eval m
  change matrix g⁻¹ = S
  have hX (i k : Fin (d + 1)) (hne : X i k ≠ 0) :
      3 ≤ i.val ∧ k.val = i.val + 1 ∧ k.val ≤ j.val := by
    apply connectorSum_nonzero j signs i k
    change Z i k ≠ 0
    intro h
    exact hne (by simp [X, h])
  have hpowers (l : ℕ) : ∀ i k : Fin (d + 1), (X ^ l) i k ≠ 0 →
      k.val = i.val + l ∧ (0 < l → 3 ≤ i.val ∧ k.val ≤ j.val) := by
    induction l with
    | zero =>
      intro i k h
      have he : i = k := by
        by_contra hne
        exact h (by rw [pow_zero, Matrix.one_apply_ne hne])
      simp [he]
    | succ l ih =>
      intro i k h
      rw [pow_succ, Matrix.mul_apply] at h
      have hterm : ∃ t : Fin (d + 1), (X ^ l) i t * X t k ≠ 0 := by
        by_contra! hz
        exact h (Finset.sum_eq_zero fun t _ => hz t)
      obtain ⟨t, hnonzero⟩ := hterm
      have hleft : (X ^ l) i t ≠ 0 := fun he => hnonzero (by rw [he, zero_mul])
      have hright : X t k ≠ 0 := fun he => hnonzero (by rw [he, mul_zero])
      obtain ⟨ht, htail⟩ := ih i t hleft
      obtain ⟨htlo, hk, hkhi⟩ := hX t k hright
      refine ⟨by omega, fun _ => ⟨?_, hkhi⟩⟩
      by_cases hl : 0 < l
      · exact (htail hl).1
      · omega
  have hnil : X ^ n = 0 := by
    apply Matrix.ext
    intro i k
    change (X ^ n) i k = 0
    by_contra hne
    obtain ⟨hstep, hbound⟩ := hpowers n i k hne
    obtain ⟨hlo, hhi⟩ := hbound (by dsimp only [n]; omega)
    dsimp only [n] at hstep
    omega
  have hg : matrix g = 1 - X := by
    dsimp only [g, X]
    rw [sub_neg_eq_add]
    exact connector_matrix j signs
  have hgeom : matrix g * S = 1 := by
    rw [hg, show 1 - X = -(X - 1) by abel, neg_mul]
    dsimp only [S]
    rw [mul_geom_sum, hnil, zero_sub, neg_neg]
  have hleft : matrix g⁻¹ * matrix g = 1 := by
    change matrix (g⁻¹ * g) = 1
    rw [inv_mul_cancel]
    rfl
  calc
    _ = matrix g⁻¹ * (matrix g * S) := by rw [hgeom, Matrix.mul_one]
    _ = (matrix g⁻¹ * matrix g) * S := by rw [mul_assoc]
    _ = S := by rw [hleft, Matrix.one_mul]

theorem connector_inverse_entry (i j : Fin (d + 1)) (signs : Fin d → ℤˣ)
    (_hi : 3 ≤ i.val) (_hij : i ≤ j) :
    matrix (((connectorWord j signs).eval m)⁻¹) i j =
      (-1 : ZMod m) ^ (j.val - i.val) *
        ∏ c ∈ Finset.univ.filter (fun c : Fin d => i.val ≤ c.val ∧ c.val < j.val),
          ((signs c : ℤ) : ZMod m) := by
  let entry (i j : Fin (d + 1)) : ZMod m :=
    (-1 : ZMod m) ^ (j.val - i.val) *
      ∏ c ∈ Finset.univ.filter (fun c : Fin d => i.val ≤ c.val ∧ c.val < j.val),
        ((signs c : ℤ) : ZMod m)
  have hentry (n : ℕ) : ∀ (j : Fin (d + 1)), j.val = n →
      ∀ i : Fin (d + 1), 3 ≤ i.val → i ≤ j →
        matrix (((connectorWord j signs).eval m)⁻¹) i j = entry i j := by
    induction n with
    | zero =>
      intro j hj i hi hij
      have hle : i.val ≤ j.val := hij
      omega
    | succ n ih =>
      intro j hj i hi hij
      by_cases he : i = j
      · subst i
        have hfix : FixesRow ((connectorWord j signs).eval m) j := by
          apply eval_fixesRow
          intro a ha h
          exact (ne_of_lt (connector_letter_bound j signs ha).2) (congrArg Fin.val h)
        rw [fixesRow_inv hfix j, Matrix.one_apply_eq]
        simp only [entry, Nat.sub_self, pow_zero, one_mul]
        have hEmpty : Finset.univ.filter (fun c : Fin d => j.val ≤ c.val ∧ c.val < j.val) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [hEmpty, Finset.prod_empty]
      · have hlt : i < j := lt_of_le_of_ne hij he
        have hij' : i.val < j.val := hlt
        let c : Fin d := ⟨n, by have := j.isLt; omega⟩
        have hjc : j = c.succ := Fin.ext hj
        have hc : 3 ≤ c.val := by change 3 ≤ n; omega
        have hipre : i ≤ c.castSucc := by change i.val ≤ n; omega
        have hprev := ih c.castSucc rfl i hi hipre
        have hColumn : FixesColumn ((connectorWord c.castSucc signs).eval m) c.succ := by
          apply eval_fixesColumn
          intro a ha h
          have hlt := (connector_letter_bound _ _ ha).2
          have hval := congrArg Fin.val h
          change a.1.val + 1 = c.val + 1 at hval
          change a.1.val < c.val at hlt
          omega
        have hzero := fixesColumn_inv hColumn i
        have hne : i ≠ c.succ := fun h => he (h.trans hjc.symm)
        rw [Matrix.one_apply_ne hne] at hzero
        rw [hjc, connectorWord_succ c hc signs]
        change matrix ((generator m c ^ (signs c : ℤ) *
          (connectorWord c.castSucc signs).eval m)⁻¹) i c.succ = _
        rw [mul_inv_rev]
        change (matrix (((connectorWord c.castSucc signs).eval m)⁻¹) *
          matrix ((generator m c ^ (signs c : ℤ))⁻¹) : SquareMatrix d m) i c.succ = _
        rw [inverse_letter_matrix, Matrix.mul_transvection_apply_same, hzero, zero_add, hprev]
        have hinsert :
            Finset.univ.filter (fun a : Fin d => i.val ≤ a.val ∧ a.val < c.succ.val) =
              insert c (Finset.univ.filter (fun a : Fin d => i.val ≤ a.val ∧ a.val < c.castSucc.val)) := by
          have hip : i.val ≤ c.val := hipre
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← Fin.val_inj]
          change (i.val ≤ a.val ∧ a.val < c.val + 1) ↔
            a.val = c.val ∨ (i.val ≤ a.val ∧ a.val < c.val)
          omega
        have hnot : c ∉ Finset.univ.filter (fun a : Fin d =>
            i.val ≤ a.val ∧ a.val < c.castSucc.val) := by
          intro h
          exact (lt_irrefl c.val) (Finset.mem_filter.mp h).2.2
        have hpower : c.succ.val - i.val = (c.castSucc.val - i.val) + 1 := by
          have hip : i.val ≤ c.val := hipre
          change c.val + 1 - i.val = c.val - i.val + 1
          omega
        simp only [entry, hinsert, Finset.prod_insert hnot, hpower, pow_succ]
        ring
  exact hentry j.val j rfl i _hi _hij

private theorem selector_letter_row_bound (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) (r : Roots d 3) {a : Fin d × ℤˣ}
    (ha : a ∈ R.block signs u (.inr r)) : a.1.val ≤ r.val.row.val + 2 := by
  simp only [Reservoir.block, Word.changeSigns] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (R.supported r (u r) b hb)
  have hval := congrArg Fin.val hk
  change r.val.row.val + k.val = b.1.val at hval
  change b.1.val ≤ r.val.row.val + 2
  have := k.isLt
  omega

private theorem block_letter_column_bound (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) (b : Fin (d + 1) ⊕ Roots d 3) {a : Fin d × ℤˣ}
    (ha : a ∈ R.block signs u b) : a.1.val < (blockColumn b).val := by
  cases b with
  | inl j =>
    exact (connector_letter_bound j (signs.connector j) ha).2
  | inr r =>
    have hcolor := selector_letter_row_bound R signs u r ha
    have hgap := r.property
    change 3 ≤ r.val.col.val - r.val.row.val at hgap
    change a.1.val < r.val.col.val
    omega

private theorem baseline_letter_column_bound (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) {a : Fin d × ℤˣ} (ha : a ∈ R.baselinePrefix signs r) :
    a.1.val < r.val.col.val := by
  unfold Reservoir.baselinePrefix at ha
  obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
  have hcol := block_letter_column_bound R signs 0 b hab
  rw [baselineBlocks_split] at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hcol.trans (earlierColumns_col_lt r.val.col hb)
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hcol
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
      change a.1.val < s.val.col.val at hcol
      rwa [(earlierRows_indices r hs).2] at hcol

theorem conjugatedMatrixUnit_support (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (i j : Fin (d + 1)) (_hne : R.conjugatedMatrixUnit signs r i j ≠ 0) :
    i ≤ r.val.row ∧ j ≤ r.val.col ∧ i.val + 3 ≤ j.val := by
  let g := (R.baselinePrefix signs r).eval m
  have hne : matrix g i r.val.row * matrix g⁻¹ r.triple.root.col j ≠ 0 := by
    exact (conjugatedMatrixUnit_entry R signs r i j) ▸ _hne
  have hi : i ≤ r.val.row := by
    by_contra! hlt
    exact hne (by rw [matrix_of_lt g hlt, zero_mul])
  have hjLow : r.triple.root.col ≤ j := by
    by_contra! hlt
    exact hne (by rw [matrix_of_lt g⁻¹ hlt, mul_zero])
  have hgap := r.property
  change 3 ≤ r.val.col.val - r.val.row.val at hgap
  have hupper : j ≤ r.val.col := by
    by_contra! hlt
    have hltNat : r.val.col.val < j.val := hlt
    have hfix : FixesColumn g j := by
      apply eval_fixesColumn
      intro a ha he
      have hBound := baseline_letter_column_bound R signs r ha
      have hindex := congrArg Fin.val he
      change a.1.val + 1 = j.val at hindex
      omega
    have hneIdx : r.triple.root.col ≠ j := by
      intro he
      have hindex := congrArg Fin.val he
      change r.val.row.val + 2 + 1 = j.val at hindex
      omega
    have hz := fixesColumn_inv hfix r.triple.root.col
    rw [Matrix.one_apply_ne hneIdx] at hz
    exact hne (by rw [hz, mul_zero])
  have hiNat : i.val ≤ r.val.row.val := hi
  have hjNat : r.val.row.val + 2 + 1 ≤ j.val := hjLow
  exact ⟨hi, hupper, by omega⟩

private theorem pivot_eq_connector (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) :
    R.conjugatedMatrixUnit signs r r.val.row r.val.col =
      matrix (((connectorWord r.val.col (signs.connector r.val.col)).eval m)⁻¹)
        r.triple.root.col r.val.col := by
  let g := (R.baselinePrefix signs r).eval m
  let P := Word.eval ((earlierColumns r.val.col).flatMap (R.block signs 0)) m
  let C := (connectorWord r.val.col (signs.connector r.val.col)).eval m
  let B := Word.eval ((earlierRows r).flatMap fun s => R.block signs 0 (.inr s)) m
  have hsplit : g = P * C * B := by
    change (R.baselinePrefix signs r).eval m = _
    simp only [Reservoir.baselinePrefix, baselineBlocks_split, List.flatMap_append, List.flatMap_cons,
      List.flatMap_map, Word.eval_append, Reservoir.block,
      P, C, B, mul_assoc]
  have hP : FixesColumn P r.val.col := by
    apply eval_fixesColumn
    intro a ha he
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
    have hcolor := block_letter_column_bound R signs 0 b hab
    have hcol := earlierColumns_col_lt r.val.col hb
    have heVal := congrArg Fin.val he
    change a.1.val + 1 = r.val.col.val at heVal
    omega
  have hB : FixesRow B r.triple.root.col := by
    apply eval_fixesRow
    intro a ha he
    obtain ⟨s, hs, has⟩ := List.mem_flatMap.mp ha
    have hcolor := selector_letter_row_bound R signs 0 s has
    have hrow := (earlierRows_indices r hs).1
    have heVal := congrArg Fin.val he
    change a.1.val = r.val.row.val + 2 + 1 at heVal
    omega
  rw [conjugatedMatrixUnit_entry, matrix_diagonal, one_mul]
  change matrix g⁻¹ r.triple.root.col r.val.col = matrix C⁻¹ r.triple.root.col r.val.col
  rw [hsplit, mul_inv_rev, mul_inv_rev, mul_entry_of_fixesRow _ _ (fixesRow_inv hB),
    mul_entry_of_fixesColumn _ _ (fixesColumn_inv hP)]

private theorem tripleColumn_bounds (r : Roots d 3) :
    3 ≤ r.triple.root.col.val ∧ r.triple.root.col ≤ r.val.col := by
  have hr := r.property
  change 3 ≤ r.val.col.val - r.val.row.val at hr
  change 3 ≤ r.val.row.val + 2 + 1 ∧ r.val.row.val + 2 + 1 ≤ r.val.col.val
  omega

theorem conjugatedMatrixUnit_pivot (R : Reservoir d m) (r : Roots d 3) :
    R.conjugatedMatrixUnit (ReservoirSigns.positive d) r r.val.row r.val.col =
      (-1 : ZMod m) ^ (r.val.height - 3) := by
  obtain ⟨hlo, hle⟩ := tripleColumn_bounds r
  rw [pivot_eq_connector, connector_inverse_entry _ _ _ hlo hle]
  have hdist : r.val.col.val - r.triple.root.col.val = r.val.height - 3 := by
    change r.val.col.val - (r.val.row.val + 2 + 1) = r.val.col.val - r.val.row.val - 3
    omega
  simp [ReservoirSigns.positive, hdist]

theorem conjugatedMatrixUnit_signed_pivot (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) :
    IsUnit (R.conjugatedMatrixUnit signs r r.val.row r.val.col) := by
  obtain ⟨hlo, hle⟩ := tripleColumn_bounds r
  rw [pivot_eq_connector, connector_inverse_entry _ _ _ hlo hle]
  apply IsUnit.mul (isUnit_neg_one.pow _)
  let s := Finset.univ.filter (fun c : Fin d =>
    r.triple.root.col.val ≤ c.val ∧ c.val < r.val.col.val)
  let castUnit := Units.map ((Int.castRingHom (ZMod m)).toMonoidHom)
  change IsUnit (∏ c ∈ s, ((signs.connector r.val.col c : ℤ) : ZMod m))
  exact ⟨∏ c ∈ s, castUnit (signs.connector r.val.col c), by simp [castUnit]⟩

private def orderedRoots (d : ℕ) : List (Roots d 3) :=
  (List.finRange (d + 1)).flatMap columnRoots

private def RootEarlier (r s : Roots d 3) : Prop :=
  r.val.col.val < s.val.col.val ∨
    (r.val.col = s.val.col ∧ r.val.row.val < s.val.row.val)

private theorem finRange_pairwise_lt (n : ℕ) :
    (List.finRange n).Pairwise (fun i j => i.val < j.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simpa only [List.getElem_finRange, Fin.val_cast] using hlt

private theorem orderedRoots_pairwise (d : ℕ) : (orderedRoots d).Pairwise RootEarlier := by
  unfold orderedRoots
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro j _
    rw [columnRoots, List.pairwise_filterMap]
    refine (finRange_pairwise_lt (d + 1)).imp ?_
    intro i i' hlt r hr s hs
    obtain ⟨hrRow, hrCol⟩ := columnRoot_indices hr
    obtain ⟨hsRow, hsCol⟩ := columnRoot_indices hs
    exact Or.inr ⟨hrCol.trans hsCol.symm, by rwa [hrRow, hsRow]⟩
  · refine (finRange_pairwise_lt (d + 1)).imp ?_
    intro j j' hlt r hr s hs
    exact Or.inl (by rwa [columnRoots_col hr, columnRoots_col hs])

private theorem mem_orderedRoots (r : Roots d 3) : r ∈ orderedRoots d := by
  refine List.mem_flatMap.mpr ⟨r.val.col, by simp, ?_⟩
  exact List.mem_filterMap.mpr ⟨r.val.row, by simp, columnRoot_self r⟩

private def selectorMultiplier (signs : ReservoirSigns d) (r : Roots d 3) : ZMod m :=
  ((r.triple.root.signMultiplier (signs.selector r) : ℤ) : ZMod m)

private theorem selectorMultiplier_sq (signs : ReservoirSigns d) (r : Roots d 3) :
    (selectorMultiplier signs r : ZMod m) * selectorMultiplier signs r = 1 := by
  unfold selectorMultiplier
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

private theorem reservoir_difference_orderedRoots (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) :
    R.difference signs u =
      ((orderedRoots d).map fun r =>
        conjugatedTransvection R signs r ((selectorMultiplier signs r : ZMod m) * u r)).prod := by
  let T (r : Roots d 3) := conjugatedTransvection R signs r ((selectorMultiplier signs r : ZMod m) * u r)
  let F : Fin (d + 1) ⊕ Roots d 3 → Option (Unitriangular d m) := fun b =>
    match b with
    | .inl _ => none
    | .inr r => some (T r)
  rw [reservoir_difference_group_product]
  change ((reservoirBlocks d).filterMap F).prod = ((orderedRoots d).map T).prod
  have hlist (L : List (Fin (d + 1))) :
      (L.flatMap reservoirColumn).filterMap F = (L.flatMap columnRoots).map T := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [List.flatMap_cons, List.filterMap_append, List.map_append, ih]
      apply congrArg (· ++ (L.flatMap columnRoots).map T)
      by_cases hj : 3 ≤ j.val
      · simp [reservoirColumn, hj, F, List.filterMap_map]
      · have hempty : columnRoots j = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro r hr
          have hcol := columnRoots_col hr
          have hgap := r.property
          change 3 ≤ r.val.col.val - r.val.row.val at hgap
          rw [hcol] at hgap
          omega
        simp [reservoirColumn, hj, hempty]
  exact congrArg List.prod (hlist (List.finRange _))

private theorem conjugatedTransvection_mem_height (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (a : ZMod m) : conjugatedTransvection R signs r a ∈ heightSubgroup d m 3 :=
  (reservoir_conjugated_transvection R signs r a).2

private theorem conjugatedTransvection_inv (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (a : ZMod m) :
    (conjugatedTransvection R signs r a)⁻¹ = conjugatedTransvection R signs r (-a) := by
  simp [conjugatedTransvection, mul_inv_rev, rootElement_inv, mul_assoc]

private theorem mul_conjugatedTransvection_entry (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (g : Unitriangular d m) (a : ZMod m) (i j : Fin (d + 1)) :
    matrix (g * conjugatedTransvection R signs r a) i j =
      matrix g i j + a * (matrix g * R.conjugatedMatrixUnit signs r : SquareMatrix d m) i j := by
  change (matrix g * matrix (conjugatedTransvection R signs r a) : SquareMatrix d m) i j = _
  rw [conjugatedTransvection_matrix, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]

private theorem left_mul_matrixUnit_zero (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (g : Unitriangular d m) (i j : Fin (d + 1))
    (h : r.val.row < i ∨ r.val.col < j) :
    (matrix g * R.conjugatedMatrixUnit signs r : SquareMatrix d m) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases h with hi | hj
  · by_cases hk : k < i
    · rw [matrix_of_lt g hk, zero_mul]
    · have hzero : R.conjugatedMatrixUnit signs r k j = 0 := by
        by_contra hn
        have hle := (conjugatedMatrixUnit_support R signs r k j hn).1
        exact (not_lt_of_ge hle) (hi.trans_le (le_of_not_gt hk))
      rw [hzero, mul_zero]
  · have hzero : R.conjugatedMatrixUnit signs r k j = 0 := by
      by_contra hn
      exact (not_lt_of_ge (conjugatedMatrixUnit_support R signs r k j hn).2.1) hj
    rw [hzero, mul_zero]

private theorem left_mul_matrixUnit_pivot (R : Reservoir d m) (signs : ReservoirSigns d)
    (r : Roots d 3) (g : Unitriangular d m) :
    (matrix g * R.conjugatedMatrixUnit signs r : SquareMatrix d m) r.val.row r.val.col =
      R.conjugatedMatrixUnit signs r r.val.row r.val.col := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r.val.row]
  · rw [matrix_diagonal, one_mul]
  · intro k _ hne
    by_cases hk : k < r.val.row
    · rw [matrix_of_lt g hk, zero_mul]
    · have hgt : r.val.row < k := lt_of_le_of_ne (le_of_not_gt hk) hne.symm
      have hzero : R.conjugatedMatrixUnit signs r k r.val.col = 0 := by
        by_contra hn
        exact (not_lt_of_ge (conjugatedMatrixUnit_support R signs r k r.val.col hn).1) hgt
      rw [hzero, mul_zero]
  · simp

private theorem ordered_product_mem_height (R : Reservoir d m) (signs : ReservoirSigns d)
    (L : List (Roots d 3)) (u : ReservoirParameters d m) :
    (L.map fun r => conjugatedTransvection R signs r (u r)).prod ∈ heightSubgroup d m 3 := by
  induction L with
  | nil => exact (heightSubgroup d m 3).one_mem
  | cons r L ih =>
    exact (heightSubgroup d m 3).mul_mem (conjugatedTransvection_mem_height R signs r (u r)) ih

/-- Eliminate the remaining pivots from the last column and row towards the first. -/
private theorem eliminate_ordered_roots (R : Reservoir d m) (signs : ReservoirSigns d)
    (L K : List (Roots d 3)) (g : Unitriangular d m)
    (hfull : orderedRoots d = L ++ K) (hg : g ∈ heightSubgroup d m 3)
    (hzero : ∀ r ∈ K, matrix g r.val.row r.val.col = 0) :
    ∃ u : ReservoirParameters d m, (L.map fun r => conjugatedTransvection R signs r (u r)).prod = g := by
  induction L using List.reverseRecOn generalizing K g with
  | nil =>
    have hZ (r : Roots d 3) : matrix g r.val.row r.val.col = 0 :=
      hzero r (by simpa only [hfull, List.nil_append] using mem_orderedRoots r)
    have hident : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      change matrix g = (1 : SquareMatrix d m)
      apply Matrix.ext
      intro i j
      by_cases h : i < j ∧ 3 ≤ j.val - i.val
      · let r : Roots d 3 := ⟨⟨(i, j), h.1⟩, h.2⟩
        exact (hZ r).trans (Matrix.one_apply_ne (ne_of_lt h.1)).symm
      · exact (mem_heightSubgroup_iff 3 g).mp hg i j h
    exact ⟨0, hident.symm⟩
  | append_singleton L r ih =>
    have hfull' : orderedRoots d = L ++ (r :: K) := by
      simpa only [List.append_assoc, List.singleton_append] using hfull
    have horder := orderedRoots_pairwise d
    rw [hfull'] at horder
    obtain ⟨_, hLater, hAcross⟩ := List.pairwise_append.mp horder
    obtain ⟨w, hw⟩ := conjugatedMatrixUnit_signed_pivot R signs r
    let a : ZMod m := matrix g r.val.row r.val.col * (↑(w⁻¹) : ZMod m)
    have hsolve : a * R.conjugatedMatrixUnit signs r r.val.row r.val.col =
        matrix g r.val.row r.val.col := by
      rw [← hw]
      simp [a, mul_assoc]
    let g' := g * conjugatedTransvection R signs r (-a)
    have hg' : g' ∈ heightSubgroup d m 3 :=
      (heightSubgroup d m 3).mul_mem hg (conjugatedTransvection_mem_height R signs r (-a))
    have hzero' (s : Roots d 3) (hs : s ∈ r :: K) : matrix g' s.val.row s.val.col = 0 := by
      rcases List.mem_cons.mp hs with heq | hs
      · subst s
        change matrix (g * conjugatedTransvection R signs r (-a)) r.val.row r.val.col = 0
        rw [mul_conjugatedTransvection_entry, left_mul_matrixUnit_pivot, neg_mul, hsolve, add_neg_cancel]
      · have hb := List.rel_of_pairwise_cons hLater hs
        have hOutside : r.val.row < s.val.row ∨ r.val.col < s.val.col := by
          rcases hb with hcol | ⟨_, hrow⟩
          · exact Or.inr hcol
          · exact Or.inl hrow
        change matrix (g * conjugatedTransvection R signs r (-a)) s.val.row s.val.col = 0
        rw [mul_conjugatedTransvection_entry, left_mul_matrixUnit_zero R signs r g _ _ hOutside,
          mul_zero, add_zero, hzero s hs]
    obtain ⟨u, hu⟩ := ih (K := r :: K) (g := g') hfull' hg' hzero'
    let v (s : Roots d 3) := if s = r then a else u s
    have hmap : L.map (fun s => conjugatedTransvection R signs s (v s)) =
        L.map (fun s => conjugatedTransvection R signs s (u s)) := by
      apply List.map_congr_left
      intro s hs
      have hne : s ≠ r := by
        intro he
        subst s
        have hb := hAcross r hs r List.mem_cons_self
        simp [RootEarlier] at hb
      simp [v, hne]
    refine ⟨v, ?_⟩
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hmap, hu]
    have hv : v r = a := by simp [v]
    rw [hv]
    change g * conjugatedTransvection R signs r (-a) * conjugatedTransvection R signs r a = g
    rw [← conjugatedTransvection_inv R signs r a, mul_assoc, inv_mul_cancel, mul_one]

private theorem reservoir_difference_range (R : Reservoir d m) (signs : ReservoirSigns d) :
    Set.range (R.difference signs) = (heightSubgroup d m 3 : Set (Unitriangular d m)) := by
  ext g
  constructor
  · rintro ⟨u, rfl⟩
    rw [reservoir_difference_orderedRoots]
    exact ordered_product_mem_height R signs _ _
  · intro hg
    have hprefix : orderedRoots d = orderedRoots d ++ [] := by simp
    have hzero : ∀ r ∈ ([] : List (Roots d 3)), matrix g r.val.row r.val.col = 0 := by
      intro r hr
      simp at hr
    obtain ⟨v, hprod⟩ := eliminate_ordered_roots R signs (orderedRoots d) [] g hprefix hg hzero
    let u : ReservoirParameters d m := fun r => selectorMultiplier signs r * v r
    have hparam (r : Roots d 3) : (selectorMultiplier signs r : ZMod m) * u r = v r := by
      dsimp only [u]
      rw [← mul_assoc, selectorMultiplier_sq, one_mul]
    refine ⟨u, ?_⟩
    rw [reservoir_difference_orderedRoots]
    simpa only [hparam] using hprod

/-- Lemma 4. The range is exactly U₃, including membership of every difference. -/
theorem lemma4 (R : Reservoir d m) (_hm : 0 < m) :
    Set.range (R.difference (ReservoirSigns.positive d)) =
      (heightSubgroup d m 3 : Set (Unitriangular d m)) := by
  exact reservoir_difference_range R (ReservoirSigns.positive d)

/-- Remark 3. The reservoir parameterization is bijective onto U₃. -/
theorem remark3 (R : Reservoir d m) (_hm : 0 < m) :
    Set.BijOn (R.difference (ReservoirSigns.positive d)) Set.univ
      (heightSubgroup d m 3 : Set (Unitriangular d m)) := by
  classical
  let _ : NeZero m := ⟨Nat.ne_of_gt _hm⟩
  let _ : Finite (MatrixGroup d m) := Finite.of_injective (fun g => g.val) Units.val_injective
  let _ := Fintype.ofFinite ↥(heightSubgroup d m 3)
  have hrange := lemma4 R _hm
  have hmem (u : ReservoirParameters d m) :
      R.difference (ReservoirSigns.positive d) u ∈ heightSubgroup d m 3 := by
    change R.difference (ReservoirSigns.positive d) u ∈ (heightSubgroup d m 3 : Set _)
    rw [← hrange]
    exact Set.mem_range_self u
  let f (u : ReservoirParameters d m) : ↥(heightSubgroup d m 3) :=
    ⟨R.difference (ReservoirSigns.positive d) u, hmem u⟩
  have hsurj : Function.Surjective f := by
    intro g
    have hg : g.val ∈ Set.range (R.difference (ReservoirSigns.positive d)) := by
      rw [hrange]
      exact g.property
    obtain ⟨u, hu⟩ := hg
    exact ⟨u, Subtype.ext hu⟩
  have hcard : Fintype.card (ReservoirParameters d m) = Fintype.card ↥(heightSubgroup d m 3) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, heightSubgroup_card 3 _hm,
      Nat.card_fun, Nat.card_zmod]
  obtain ⟨hinj, _⟩ := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
  refine ⟨fun u _ => hmem u, fun u _ v _ he => hinj (Subtype.ext he), ?_⟩
  intro g hg
  obtain ⟨u, hu⟩ := hsurj ⟨g, hg⟩
  exact ⟨u, Set.mem_univ u, congrArg Subtype.val hu⟩

/-- H_c, the inventory of the positive baseline. -/
def Reservoir.inventory (R : Reservoir d m) (c : Fin d) : ℕ :=
  (R.word (ReservoirSigns.positive d) 0).literalInventory c

def connectorInventory (c : Fin d) : ℕ :=
  if 3 ≤ c.val then d - c.val else 0

/-- b_c, the largest unsigned contribution of any one sign choice at color c. -/
def Reservoir.maxSignWeight (R : Reservoir d m) (c : Fin d) : ℕ :=
  max (if 3 ≤ c.val then 1 else 0)
    (Finset.univ.sup fun r : Roots d 3 => (R.family r 0).literalInventory c)

theorem reservoir_rank_two_exists : Nonempty (Reservoir 2 m) := by
  let _ := roots_height_three_rank_two
  exact ⟨{
    family := fun r => isEmptyElim r
    isSelector := fun r => isEmptyElim r
    supported := fun r => isEmptyElim r }⟩

theorem reservoir_rank_two_empty (R : Reservoir 2 m) (signs : ReservoirSigns 2)
    (u : ReservoirParameters 2 m) :
    R.word signs u = [] ∧ R.inventory = 0 ∧ R.maxSignWeight = 0 := by
  let _ := roots_height_three_rank_two
  have hblocks : reservoirBlocks 2 = [] := by decide
  have hword (signs' : ReservoirSigns 2) (u' : ReservoirParameters 2 m) :
      R.word signs' u' = [] := by simp [Reservoir.word, hblocks]
  refine ⟨hword signs u, ?_, ?_⟩
  · funext c
    simp [Reservoir.inventory, hword, Word.literalInventory, Word.project]
  · funext c
    have hc : ¬ 3 ≤ c.val := by have := c.isLt; omega
    simp [Reservoir.maxSignWeight, hc]

private theorem connector_literalInventory (j : Fin (d + 1)) (signs : Fin d → ℤˣ) (c : Fin d) :
    (connectorWord j signs).literalInventory c = if c ∈ connectorColors j then 1 else 0 := by
  let colors := (List.finRange d).reverse.filter (fun c => decide (c ∈ connectorColors j))
  have hreverse : (List.finRange d).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange d)
  have hnodup : colors.Nodup := hreverse.filter _
  have hmem : c ∈ colors ↔ c ∈ connectorColors j := by simp [colors]
  have htest : (fun a : Fin d => decide (a = c)) = (fun a => a == c) := by
    funext a
    by_cases ha : a = c <;> simp [ha]
  change (((colors.map fun a => (a, signs a)).filter
    fun a => decide (a.1 ∈ ({c} : Finset (Fin d)))).length) = _
  simp only [List.filter_map, List.length_map, Function.comp_def, Finset.mem_singleton]
  rw [htest, ← List.countP_eq_length_filter, ← List.count_eq_countP, hnodup.count]
  simp only [hmem]

private theorem connector_positive (j : Fin (d + 1)) :
    (connectorWord j (fun _ => 1)).Positive := by
  intro a ha
  unfold connectorWord at ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  rfl

private theorem connector_changeSigns (j : Fin (d + 1)) (signs : Fin d → ℤˣ) :
    (connectorWord j (fun _ => 1)).changeSigns signs = connectorWord j signs := by
  simp [connectorWord, Word.changeSigns, List.map_map, Function.comp_def]

private def ReservoirSigns.atBlock (signs : ReservoirSigns d) :
    (Fin (d + 1) ⊕ Roots d 3) → Fin d → ℤˣ :=
  Sum.elim signs.connector signs.selector

private theorem block_sign_inventories (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) (b : Fin (d + 1) ⊕ Roots d 3) (c : Fin d) :
    let base := (R.block (ReservoirSigns.positive d) 0 b).literalInventory c
    (R.block signs u b).literalInventory c = base ∧
      (R.block signs u b).netInventory c = (signs.atBlock b c : ℤ) * (base : ℤ) := by
  cases b with
  | inl j =>
    have h := changeSigns_inventory (connectorWord j (fun _ => 1)) (connector_positive j)
      (signs.connector j) c
    rw [connector_changeSigns] at h
    exact h
  | inr r =>
    have h := changeSigns_inventory (R.family r (u r)) ((R.isSelector r).2 _) (signs.selector r) c
    have hbase := (changeSigns_inventory (R.family r 0) ((R.isSelector r).2 0) (fun _ => 1) c).1
    rw [congrFun ((R.isSelector r).1.literal (u r)) c, ← hbase] at h
    exact h

private theorem literalInventory_flatMap {α : Type*} (l : List α) (f : α → Word d) (c : Fin d) :
    Word.literalInventory (l.flatMap f) c = (l.map fun x => (f x).literalInventory c).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, Word.literalInventory_append, ih]

private theorem sum_columns (cols : List (Fin (d + 1))) (f : Fin (d + 1) ⊕ Roots d 3 → ℕ) :
    ((cols.flatMap reservoirColumn).map f).sum =
      (cols.map fun j => if 3 ≤ j.val then f (.inl j) else 0).sum +
        ((cols.flatMap columnRoots).map fun r => f (.inr r)).sum := by
  induction cols with
  | nil => rfl
  | cons j cols ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    by_cases hj : 3 ≤ j.val
    · simp only [reservoirColumn, ite_eq_left hj, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def]
      omega
    · have hroots : columnRoots j = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        have hcol := columnRoots_col hr
        have hheight : 3 ≤ r.val.col.val - r.val.row.val := r.property
        rw [hcol] at hheight
        omega
      simp [reservoirColumn, hj, hroots]

private theorem sum_complete_list {α : Type*} [Fintype α] [DecidableEq α] (l : List α)
    (hn : l.Nodup) (hm : ∀ a, a ∈ l) (f : α → ℕ) : (l.map f).sum = ∑ a, f a := by
  have hl : l.toFinset = Finset.univ := by
    ext a
    simp [hm a]
  rw [← hl, List.sum_toFinset f hn]

theorem reservoir_inventory_formula (R : Reservoir d m) (c : Fin d) :
    R.inventory c =
      connectorInventory c + ∑ r : Roots d 3, (R.family r 0).literalInventory c := by
  let weight (b : Fin (d + 1) ⊕ Roots d 3) :=
    (R.block (ReservoirSigns.positive d) 0 b).literalInventory c
  rw [Reservoir.inventory, Reservoir.word, literalInventory_flatMap]
  change ((reservoirBlocks d).map weight).sum = _
  rw [reservoirBlocks, sum_columns]
  change ((List.finRange (d + 1)).map fun j => if 3 ≤ j.val then weight (.inl j) else 0).sum +
    ((orderedRoots d).map (fun r => weight (.inr r))).sum = _
  have hn : (orderedRoots d).Nodup := (orderedRoots_pairwise d).imp (by
    intro r s h hEq
    subst s
    rcases h with h | h
    · exact (lt_irrefl _) h
    · exact (lt_irrefl _) h.2)
  rw [sum_complete_list (List.finRange (d + 1)) (List.nodup_finRange _) List.mem_finRange,
    sum_complete_list (orderedRoots d) hn mem_orderedRoots]
  congr 1
  · have hterm (j : Fin (d + 1)) :
        (if 3 ≤ j.val then weight (.inl j) else 0) =
          if 3 ≤ c.val ∧ c.val < j.val then 1 else 0 := by
      have hweight : weight (.inl j) = if 3 ≤ c.val ∧ c.val < j.val then 1 else 0 := by
        simpa [weight, Reservoir.block, connectorColors] using
          connector_literalInventory j ((ReservoirSigns.positive d).connector j) c
      rw [hweight]
      by_cases hj : 3 ≤ j.val
      · rw [ite_eq_left hj]
      · have hc : ¬ (3 ≤ c.val ∧ c.val < j.val) := by omega
        rw [ite_eq_right hj, ite_eq_right hc]
    simp_rw [hterm]
    by_cases hc : 3 ≤ c.val
    · simp only [hc, true_and, connectorInventory, ite_true]
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter fun j : Fin (d + 1) => c.val < j.val) =
          Finset.Ioi c.castSucc := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
        rfl
      rw [hfilter]
      simp [Fin.card_Ioi]
    · simp [hc, connectorInventory]
  · apply Finset.sum_congr rfl
    intro r _
    exact (changeSigns_inventory (R.family r 0) ((R.isSelector r).2 0)
      ((ReservoirSigns.positive d).selector r) c).1

private theorem netInventory_flatMap {α : Type*} (l : List α) (f : α → Word d) (c : Fin d) :
    Word.netInventory (l.flatMap f) c = (l.map fun x => (f x).netInventory c).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, Word.netInventory_append, ih]

private theorem sum_map_eq_sum_get {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  simp only [List.get_eq_getElem]

private def reservoirWeight (R : Reservoir d m) (c : Fin d) (i : Fin (reservoirBlocks d).length) :
    ℕ := (R.block (ReservoirSigns.positive d) 0 ((reservoirBlocks d).get i)).literalInventory c

private theorem reservoir_inventory_eq_sum_weights (R : Reservoir d m) (c : Fin d) :
    R.inventory c = ∑ i, reservoirWeight R c i := by
  simp only [Reservoir.inventory, Reservoir.word, literalInventory_flatMap, sum_map_eq_sum_get,
    reservoirWeight]

private theorem reservoir_netInventory_eq_sum_weights (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) (c : Fin d) :
    (R.word signs u).netInventory c =
      ∑ i, (signs.atBlock ((reservoirBlocks d).get i) c : ℤ) * (reservoirWeight R c i : ℤ) := by
  simp only [Reservoir.word, netInventory_flatMap, sum_map_eq_sum_get]
  exact Finset.sum_congr rfl fun i _ => (block_sign_inventories R signs u ((reservoirBlocks d).get i) c).2

theorem reservoir_word_literalInventory (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) : (R.word signs u).literalInventory = R.inventory := by
  funext c
  simp only [Reservoir.inventory, Reservoir.word, literalInventory_flatMap]
  apply congrArg List.sum
  exact List.map_congr_left fun b _ => (block_sign_inventories R signs u b c).1

theorem reservoir_netInventory_congr_at_color (R : Reservoir d m) (signs signs' : ReservoirSigns d)
    (u : ReservoirParameters d m) (c : Fin d)
    (hselector : ∀ r, signs.selector r c = signs'.selector r c)
    (hconnector : ∀ j, signs.connector j c = signs'.connector j c) :
    (R.word signs u).netInventory c = (R.word signs' u).netInventory c := by
  rw [reservoir_netInventory_eq_sum_weights, reservoir_netInventory_eq_sum_weights]
  apply Finset.sum_congr rfl
  intro i _
  cases (reservoirBlocks d).get i <;> simp [ReservoirSigns.atBlock, hselector, hconnector]

theorem reservoir_positive_netInventory (R : Reservoir d m) (c : Fin d) :
    (R.word (ReservoirSigns.positive d) 0).netInventory c = (R.inventory c : ℤ) := by
  have hsign (b : Fin (d + 1) ⊕ Roots d 3) : (ReservoirSigns.positive d).atBlock b c = 1 := by
    cases b <;> rfl
  simp only [reservoir_netInventory_eq_sum_weights, reservoir_inventory_eq_sum_weights, Nat.cast_sum,
    hsign, Units.val_one, one_mul]

private theorem reservoir_weight_le (R : Reservoir d m) (c : Fin d) (i : Fin (reservoirBlocks d).length) :
    reservoirWeight R c i ≤ R.maxSignWeight c := by
  cases hb : (reservoirBlocks d).get i with
  | inl j =>
    have hc : c ∈ connectorColors j → 3 ≤ c.val := by
      intro h
      exact (Finset.mem_filter.mp h).2.1
    have h := show reservoirWeight R c i = if c ∈ connectorColors j then 1 else 0 from by
      unfold reservoirWeight
      rw [hb]
      exact connector_literalInventory j _ c
    rw [h]
    by_cases hmem : c ∈ connectorColors j
    · simp [hmem, Reservoir.maxSignWeight, hc hmem]
    · simp [hmem]
  | inr r =>
    have h := (changeSigns_inventory (R.family r 0) ((R.isSelector r).2 0) (fun _ => 1) c).1
    unfold reservoirWeight
    rw [hb]
    change ((R.family r 0).changeSigns (fun _ => 1)).literalInventory c ≤ R.maxSignWeight c
    rw [h]
    exact (Finset.le_sup (f := fun r : Roots d 3 => (R.family r 0).literalInventory c)
      (Finset.mem_univ r)).trans (le_max_right _ _)

/-- Corollary 2. Sign choices preserve common inventories and coverage of U₃. -/
theorem corollary2 (R : Reservoir d m) (_hm : 0 < m) (signs : ReservoirSigns d) :
    (∀ u, (R.word signs u).literalInventory = R.inventory ∧
      (R.word signs u).netInventory = (R.word signs 0).netInventory) ∧
    Set.range (R.difference signs) = (heightSubgroup d m 3 : Set (Unitriangular d m)) := by
  refine ⟨fun u => ⟨reservoir_word_literalInventory R signs u, ?_⟩,
    reservoir_difference_range R signs⟩
  funext c
  simp only [reservoir_netInventory_eq_sum_weights]

theorem reservoir_difference_inventory (R : Reservoir d m) (signs : ReservoirSigns d)
    (u : ReservoirParameters d m) (c : Fin d) :
    ((R.word signs u) ++ (R.word signs 0).inverse).literalInventory c =
      2 * R.inventory c := by
  have hinverse (w : Word d) : w.inverse.literalInventory c = w.literalInventory c := by
    simp [Word.inverse, Word.literalInventory, Word.project, List.filter_map, List.filter_reverse,
      Function.comp_def]
  rw [Word.literalInventory_append, hinverse, reservoir_word_literalInventory,
    reservoir_word_literalInventory, two_mul]

private theorem signed_discrepancy {s : ℕ} (w : Fin s → ℕ) (z : ℝ)
    (hz : z ∈ Set.Icc (-((∑ r, w r : ℕ) : ℝ)) ((∑ r, w r : ℕ) : ℝ)) :
    ∃ signs : Fin s → ℤˣ,
      |z - ∑ r, ((signs r : ℤ) : ℝ) * (w r : ℝ)| ≤ (Finset.univ.sup w : ℕ) := by
  classical
  let H : ℝ := (∑ r, w r : ℕ)
  let b : ℝ := (Finset.univ.sup w : ℕ)
  let y := (H - z) / 2
  let P (j : ℕ) := ∑ r : Fin s, if r.val < j then (w r : ℝ) else 0
  have hy : 0 ≤ y ∧ y ≤ H := by
    have hz₁ : -H ≤ z := hz.1
    have hz₂ : z ≤ H := hz.2
    dsimp only [y]
    constructor <;> linarith only [hz₁, hz₂]
  have hfirst : P 0 = 0 := by simp [P]
  have hlast : P s = H := by simp [P, H, Nat.cast_sum]
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hstep (j : ℕ) (hj : j < s) : P (j + 1) = P j + (w ⟨j, hj⟩ : ℝ) := by
    let i : Fin s := ⟨j, hj⟩
    have hpoint (r : Fin s) :
        (if r.val < j + 1 then (w r : ℝ) else 0) =
          (if r.val < j then (w r : ℝ) else 0) + (if r = i then (w r : ℝ) else 0) := by
      by_cases heq : r = i
      · subst r
        simp [i]
      · have hne : r.val ≠ j := fun h => heq (Fin.ext h)
        have hlt : r.val < j + 1 ↔ r.val < j := by omega
        simp [heq, hlt]
    simp only [P]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib]
    simp [i]
  have hs : y ≤ P s := by rw [hlast]; exact hy.2
  have hreached : ∃ j, y ≤ P j := ⟨s, hs⟩
  let k := Nat.find hreached
  have hk : y ≤ P k := Nat.find_spec hreached
  have hks : k ≤ s := Nat.find_min' hreached hs
  obtain ⟨j, hj⟩ : ∃ j, |y - P j| ≤ b / 2 := by
    by_cases hk₀ : k = 0
    · rw [hk₀, hfirst] at hk
      refine ⟨0, ?_⟩
      rw [hfirst, le_antisymm hk hy.1, zero_sub, neg_zero, abs_zero]
      positivity
    · let i := k - 1
      have hik : i + 1 = k := by dsimp only [i]; omega
      have his : i < s := by omega
      have hylo : P i < y := lt_of_not_ge (Nat.find_min hreached (show i < k by omega))
      have hjump := hstep i his
      rw [hik] at hjump
      have hw : (w ⟨i, his⟩ : ℝ) ≤ b := by
        change (w ⟨i, his⟩ : ℝ) ≤ ((Finset.univ.sup w : ℕ) : ℝ)
        exact_mod_cast Finset.le_sup (f := w) (Finset.mem_univ (⟨i, his⟩ : Fin s))
      by_cases hnear : y - P i ≤ b / 2
      · exact ⟨i, by simpa only [abs_of_nonneg (sub_nonneg.mpr hylo.le)] using hnear⟩
      · refine ⟨k, ?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hk)]
        linarith only [lt_of_not_ge hnear, hjump, hw]
  let signs (r : Fin s) : ℤˣ := if r.val < j then -1 else 1
  have hsign (r : Fin s) : ((signs r : ℤ) : ℝ) * (w r : ℝ) =
      (w r : ℝ) - 2 * (if r.val < j then (w r : ℝ) else 0) := by
    by_cases hr : r.val < j
    · simp [signs, hr]
      ring
    · simp [signs, hr]
  have htotal : (∑ r, ((signs r : ℤ) : ℝ) * (w r : ℝ)) = H - 2 * P j := by
    simp only [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, H, P, Nat.cast_sum]
  refine ⟨signs, ?_⟩
  rw [show z - (∑ r, ((signs r : ℤ) : ℝ) * (w r : ℝ)) = (-2 : ℝ) * (y - P j) by
    rw [htotal]
    dsimp only [y]
    ring, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  linarith only [hj]

/-- Lemma 6. The sum and finite supremum are both zero when there are no weights. -/
theorem lemma6 {s : ℕ} (w : Fin s → ℕ) (_hw : ∀ r, 0 < w r) (z : ℝ)
    (_hz : z ∈ Set.Icc (-((∑ r, w r : ℕ) : ℝ)) ((∑ r, w r : ℕ) : ℝ)) :
    ∃ signs : Fin s → ℤˣ,
      |z - ∑ r, ((signs r : ℤ) : ℝ) * (w r : ℝ)| ≤ (Finset.univ.sup w : ℕ) := by
  exact signed_discrepancy w z _hz

theorem reservoir_sign_approximation (R : Reservoir d m) (z : Fin d → ℤ)
    (_hz : ∀ c, (z c).natAbs ≤ R.inventory c) :
    ∃ signs : ReservoirSigns d, ∀ c,
      (z c - (R.word signs 0).netInventory c).natAbs ≤ R.maxSignWeight c := by
  classical
  let blocks := reservoirBlocks d
  have htarget (c : Fin d) :
      (z c : ℝ) ∈ Set.Icc (-((∑ i, reservoirWeight R c i : ℕ) : ℝ))
        ((∑ i, reservoirWeight R c i : ℕ) : ℝ) := by
    have h := _hz c
    rw [reservoir_inventory_eq_sum_weights] at h
    have habs : |z c| ≤ ((∑ i, reservoirWeight R c i : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  choose atIndex hatIndex using fun c => signed_discrepancy (reservoirWeight R c) (z c) (htarget c)
  have hget : Function.Injective blocks.get := by
    intro i j hij
    have h := congrArg (fun b => blocks.idxOf b) hij
    change blocks.idxOf blocks[i.val] = blocks.idxOf blocks[j.val] at h
    have hnodup : blocks.Nodup := reservoirBlocks_nodup d
    rw [hnodup.idxOf_getElem _ i.isLt, hnodup.idxOf_getElem _ j.isLt] at h
    exact Fin.ext h
  let atBlock (b : Fin (d + 1) ⊕ Roots d 3) (c : Fin d) : ℤˣ :=
    if hb : b ∈ blocks then atIndex c (Classical.choose (List.mem_iff_get.mp hb)) else 1
  have hblock (c : Fin d) (i : Fin blocks.length) : atBlock (blocks.get i) c = atIndex c i := by
    dsimp only [atBlock]
    have hi : blocks.get i ∈ blocks := List.get_mem blocks i
    rw [dite_eq_left hi]
    exact congrArg (atIndex c) (hget (Classical.choose_spec (List.mem_iff_get.mp hi)))
  let signs : ReservoirSigns d := ⟨fun r c => atBlock (.inr r) c, fun j c => atBlock (.inl j) c⟩
  have hsign (b : Fin (d + 1) ⊕ Roots d 3) (c : Fin d) : signs.atBlock b c = atBlock b c := by
    cases b <;> rfl
  refine ⟨signs, fun c => ?_⟩
  have hsum : ((R.word signs 0).netInventory c : ℝ) =
      ∑ i, ((atIndex c i : ℤ) : ℝ) * (reservoirWeight R c i : ℝ) := by
    rw [reservoir_netInventory_eq_sum_weights]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [hsign]
    exact congrArg (fun ε : ℤˣ => ((ε : ℤ) : ℝ) * (reservoirWeight R c i : ℝ)) (hblock c i)
  have hmax : Finset.univ.sup (reservoirWeight R c) ≤ R.maxSignWeight c :=
    Finset.sup_le fun i _ => reservoir_weight_le R c i
  have hdist := (hatIndex c).trans
    (show ((Finset.univ.sup (reservoirWeight R c) : ℕ) : ℝ) ≤ (R.maxSignWeight c : ℝ) by
      exact_mod_cast hmax)
  rw [← hsum] at hdist
  have hdistInt : |z c - (R.word signs 0).netInventory c| ≤ (R.maxSignWeight c : ℤ) := by
    exact_mod_cast hdist
  rw [Int.abs_eq_natAbs] at hdistInt
  exact_mod_cast hdistInt

/-- The number ρᵢ of selector occurrences on the triple starting at i. -/
def Triple.selectorCount (t : Triple d) : ℕ := d - t.val.val - 2

theorem Triple.roots_card (t : Triple d) :
    (Finset.univ.filter (fun r : Roots d 3 => r.triple = t)).card = t.selectorCount := by
  have hcount : (Finset.Icc (t.val.val + 3) d).card = t.selectorCount := by
    rw [Nat.card_Icc, Triple.selectorCount]
    omega
  rw [← hcount]
  refine Finset.card_bij (fun r _ => r.val.col.val) ?_ ?_ ?_
  · intro r hr
    have ht := (Finset.mem_filter.mp hr).2
    have hi : r.val.row.val = t.val.val := congrArg (fun t : Triple d => t.val.val) ht
    have hk : 3 ≤ r.val.col.val - r.val.row.val := r.property
    have hj := r.val.col.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r hr s hs hcol
    have ht := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hs).2.symm
    have hrow : r.val.row.val = s.val.row.val := congrArg (fun t : Triple d => t.val.val) ht
    exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext hrow) (Fin.ext hcol)))
  · intro j hj
    have ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    let r : Roots d 3 := ⟨⟨(t.val.castSucc, ⟨j, by omega⟩), by
      change t.val.val < j
      omega⟩, by
      change 3 ≤ j - t.val.val
      omega⟩
    have ht : r.triple = t := Subtype.ext (Fin.ext rfl)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩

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

private theorem triple_inventory_at_color (t : Triple d) (v : InventoryVector) (k : Fin 3) :
    t.inventory v (t.color k) = v k := by
  have hinj : Function.Injective t.color := by
    intro k l h
    have hv : t.val.val + k.val = t.val.val + l.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  unfold Triple.inventory
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hne
    rw [ite_eq_right (fun h => hne (hinj h))]
  · simp

theorem reservoir_selector_literalInventory (R : Reservoir d m) (r : Roots d 3) (c : Fin d) :
    (R.family r 0).literalInventory c = r.triple.inventory (R.selectorInventory r) c := by
  by_cases hc : c ∈ r.triple.colors
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    exact (triple_inventory_at_color r.triple (R.selectorInventory r) k).symm
  · have hproj : (R.family r 0).project {c} = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨ha', hcol⟩ := List.mem_filter.mp ha
      have heq : a.1 = c := by simpa using hcol
      exact hc (heq ▸ R.supported r 0 a ha')
    rw [Word.literalInventory, hproj, List.length_nil, Triple.inventory_eq_zero_outside _ _ hc]

def Reservoir.UsesParetoInventories (R : Reservoir d m) : Prop :=
  ∀ r, R.selectorInventory r ∈ paretoInventories (m - 1)

def Reservoir.allocation (R : Reservoir d m) : Allocation d :=
  fun t v => (Finset.univ.filter fun r : Roots d 3 =>
    r.triple = t ∧ R.selectorInventory r = v).card

theorem reservoir_allocation_formulas (R : Reservoir d m) (_hR : R.UsesParetoInventories) :
    ValidAllocation (m - 1) R.allocation ∧
    R.inventory = allocationInventory (m - 1) R.allocation ∧
    R.maxSignWeight = allocationMaxSignWeight (m - 1) R.allocation := by
  let P := paretoInventories (m - 1)
  let rootsFor (t : Triple d) := Finset.univ.filter fun r : Roots d 3 => r.triple = t
  have hcard (t : Triple d) (v : InventoryVector) :
      ((rootsFor t).filter fun r => R.selectorInventory r = v).card = R.allocation t v := by
    unfold Reservoir.allocation
    congr 1
    ext r
    simp [rootsFor]
  have hgroup (t : Triple d) (f : InventoryVector → ℕ) :
      (∑ v ∈ P, R.allocation t v * f v) =
        ∑ r ∈ rootsFor t, f (R.selectorInventory r) := by
    calc
      _ = ∑ v ∈ P, ∑ _r ∈ (rootsFor t).filter (fun r => R.selectorInventory r = v), f v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_const_nat (fun _ _ => rfl), hcard]
      _ = _ := Finset.sum_fiberwise_of_maps_to' (g := R.selectorInventory) (fun r _ => _hR r) f
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t v hv
    rw [← hcard t v, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro r _ heq
    exact hv (heq ▸ _hR r)
  · intro t
    have h := hgroup t (fun _ => 1)
    rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one] at h
    simp only [Nat.mul_one] at h
    exact h.trans (Triple.roots_card t)
  · funext c
    rw [reservoir_inventory_formula, allocationInventory]
    congr 1
    calc
      _ = ∑ t : Triple d, ∑ r ∈ rootsFor t, (R.family r 0).literalInventory c :=
        (Finset.sum_fiberwise Finset.univ (fun r : Roots d 3 => r.triple)
          (fun r => (R.family r 0).literalInventory c)).symm
      _ = ∑ t : Triple d, ∑ r ∈ rootsFor t, t.inventory (R.selectorInventory r) c := by
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro r hr
        have ht : r.triple = t := (Finset.mem_filter.mp hr).2
        rw [reservoir_selector_literalInventory, ht]
      _ = _ := Finset.sum_congr rfl fun t _ => (hgroup t fun v => t.inventory v c).symm
  · funext c
    unfold Reservoir.maxSignWeight allocationMaxSignWeight
    congr 1
    apply le_antisymm
    · apply Finset.sup_le_iff.mpr
      intro r _
      let t := r.triple
      let v := R.selectorInventory r
      have hpos : 0 < R.allocation t v := Finset.card_pos.mpr
        ⟨r, by simp [t, v]⟩
      have hi := Finset.le_sup (f := fun x => if 0 < R.allocation t x then t.inventory x c else 0)
        (_hR r)
      rw [ite_eq_left hpos] at hi
      have ho := Finset.le_sup (f := fun t : Triple d => P.sup fun v =>
        if 0 < R.allocation t v then t.inventory v c else 0) (Finset.mem_univ t)
      rw [reservoir_selector_literalInventory]
      exact hi.trans ho
    · apply Finset.sup_le_iff.mpr
      intro t _
      apply Finset.sup_le_iff.mpr
      intro v _
      by_cases h : 0 < R.allocation t v
      · rw [ite_eq_left h]
        obtain ⟨r, hr⟩ := Finset.card_pos.mp h
        have ⟨ht, hv⟩ := (Finset.mem_filter.mp hr).2
        rw [← ht, ← hv, ← reservoir_selector_literalInventory]
        exact Finset.le_sup (f := fun r : Roots d 3 => (R.family r 0).literalInventory c)
          (Finset.mem_univ r)
      · rw [ite_eq_right h]
        exact Nat.zero_le _

theorem reservoir_of_allocation (_hm : 2 ≤ m) (z : Allocation d)
    (_hz : ValidAllocation (m - 1) z) :
    ∃ R : Reservoir d m, R.UsesParetoInventories ∧ R.allocation = z := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let P := paretoInventories (m - 1)
  let Fiber (t : Triple d) := {r : Roots d 3 // r.triple = t}
  -- The second coordinate labels the prescribed number of copies of each inventory.
  let Slot (t : Triple d) := Σ v : ↥P, Fin (z t v.val)
  have hc (t : Triple d) : Fintype.card (Fiber t) = Fintype.card (Slot t) := by
    calc
      _ = t.selectorCount := (Fintype.card_subtype _).trans (Triple.roots_card t)
      _ = _ := by
        symm
        change Fintype.card (Σ v : ↥P, Fin (z t v.val)) = t.selectorCount
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin, Finset.sum_coe_sort]
        exact _hz.2 t
  let slots (t : Triple d) : Fiber t ≃ Slot t := Fintype.equivOfCardEq (hc t)
  let assigned (r : Roots d 3) : ↥P := (slots r.triple ⟨r, rfl⟩).1
  have hassigned (t : Triple d) (r : Fiber t) : assigned r.val = (slots t r).1 := by
    obtain ⟨r, hr⟩ := r
    subst t
    rfl
  have hselector (r : Roots d 3) : ∃ A : Fin (m - 1 + 1) → Word d,
      IsCapacitySelector m r.triple.root A ∧
        (A 0).literalInventory = r.triple.inventory (assigned r).val :=
    paretoInventory_selector r.triple (m - 1) (assigned r).val (assigned r).property
  choose A hA hInventory using hselector
  let idx (u : ZMod m) : Fin (m - 1 + 1) := ⟨u.val, by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact u.val_lt⟩
  have hidx : idx 0 = 0 := Fin.ext (by simp [idx])
  let R : Reservoir d m := {
    family := fun r u => A r (idx u)
    isSelector := fun r => ⟨⟨fun u => by rw [hidx]; exact (hA r).1.literal (idx u),
      fun u => by
        rw [hidx]
        have h := (hA r).1.displacement (idx u)
        change (A r (idx u)).eval m * ((A r 0).eval m)⁻¹ =
          rootElement r.triple.root (u.val : ZMod m) at h
        simpa only [ZMod.natCast_zmod_val, id_eq] using h⟩, fun u => (hA r).2 (idx u)⟩
    supported := fun r u => by
      have h := ((hA r).1.literal (idx u)).trans (hInventory r)
      apply supported_of_literal_inventory
      intro c hc
      rw [h, Triple.inventory_eq_zero_outside _ _ hc] }
  have hR (r : Roots d 3) : R.selectorInventory r = (assigned r).val := by
    funext k
    change (A r (idx 0)).literalInventory (r.triple.color k) = (assigned r).val k
    rw [hidx, hInventory r, triple_inventory_at_color]
  have hUses : R.UsesParetoInventories := by
    intro r
    rw [hR]
    exact (assigned r).property
  refine ⟨R, hUses, funext fun t => funext fun v => ?_⟩
  by_cases hv : v ∈ P
  · let target : ↥P := ⟨v, hv⟩
    let filtered := Finset.univ.filter fun r : Roots d 3 =>
      r.triple = t ∧ R.selectorInventory r = v
    let eFiltered : ↥filtered ≃ {r : Fiber t // assigned r.val = target} := {
      toFun := fun r => by
        have ⟨ht, hv'⟩ := (Finset.mem_filter.mp r.property).2
        exact ⟨⟨r.val, ht⟩, Subtype.ext ((hR r.val).symm.trans hv')⟩
      invFun := fun r => ⟨r.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        r.val.property, (hR r.val.val).trans (congrArg Subtype.val r.property)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let eAssigned : {r : Fiber t // assigned r.val = target} ≃ {s : Slot t // s.1 = target} :=
      (slots t).subtypeEquiv (fun r => by
        rw [hassigned])
    let eCopies : {s : Slot t // s.1 = target} ≃ Fin (z t v) := {
      toFun := fun s => cast (congrArg (fun w : ↥P => Fin (z t w.val)) s.property) s.val.2
      invFun := fun i => ⟨⟨target, i⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨v', i⟩, heq⟩
        change v' = target at heq
        subst v'
        rfl
      right_inv := fun _ => rfl }
    change filtered.card = z t v
    calc
      _ = Fintype.card ↥filtered := (Fintype.card_coe _).symm
      _ = Fintype.card (Fin (z t v)) := Fintype.card_congr (eFiltered.trans (eAssigned.trans eCopies))
      _ = _ := Fintype.card_fin _
  · exact ((reservoir_allocation_formulas R hUses).1.1 t v hv).trans (_hz.1 t v hv).symm

end UnitriangularModularDiameter
