module

public import UnitriangularModularDiameter.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat

/-! # Selectors and their inventories (§1.1 and Lemma 5) -/

@[expose] public section

namespace UnitriangularModularDiameter

open scoped commutatorElement

set_option autoImplicit false

variable {d m C : ℕ}

/-- A selector indexed by a type with baseline 0 and with specified root parameters. -/
structure IsSelector {ι : Type*} [Zero ι] (r : Root d) (parameter : ι → ZMod m)
    (A : ι → Word d) : Prop where
  literal : ∀ u, (A u).literalInventory = (A 0).literalInventory
  displacement : ∀ u, (A u).eval m * ((A 0).eval m)⁻¹ = rootElement r (parameter u)

def IsPositiveSelector {ι : Type*} [Zero ι] (r : Root d) (parameter : ι → ZMod m)
    (A : ι → Word d) : Prop :=
  IsSelector r parameter A ∧ ∀ u, (A u).Positive

/-- Definition 3. The indices represent the integers 0 through C, inclusive. -/
def IsCapacitySelector (m : ℕ) (r : Root d) (A : Fin (C + 1) → Word d) : Prop :=
  IsPositiveSelector r (fun u => (u.val : ZMod m)) A

/-- Definition 5. The displacement at u is the transvection with parameter t * u. -/
def IsMultiplierSelector (m : ℕ) (r : Root d) (t : ℕ) (A : Fin (C + 1) → Word d) :
    Prop :=
  IsPositiveSelector r (fun u => (t : ZMod m) * (u.val : ZMod m)) A

def Adjacent.inventory (p : Adjacent d) (a b : ℕ) (c : Fin d) : ℕ :=
  if c = p.first then a else if c = p.second then b else 0

abbrev InventoryVector := Fin 3 → ℕ

def Triple.colors (t : Triple d) : Finset (Fin d) := Finset.univ.image t.color

def Triple.inventory (t : Triple d) (v : InventoryVector) (c : Fin d) : ℕ :=
  ∑ k : Fin 3, if t.color k = c then v k else 0

theorem Triple.inventory_eq_zero_outside (t : Triple d) (v : InventoryVector) {c : Fin d}
    (hc : c ∉ t.colors) : t.inventory v c = 0 := by
  unfold Triple.inventory
  apply Finset.sum_eq_zero
  intro k _
  have hne : t.color k ≠ c :=
    fun h => hc (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩)
  rw [ite_eq_right hne]

private def simpleRoot (c : Fin d) : Root d :=
  ⟨(c.castSucc, c.succ), by change c.val < c.val + 1; omega⟩

private theorem rootElement_zero (r : Root d) : rootElement r (0 : ZMod m) = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact Matrix.transvection_zero r.row r.col

private theorem rootElements_commute (r s : Root d) (hr : r.col ≠ s.row) (hs : s.col ≠ r.row)
    (a b : ZMod m) : Commute (rootElement r a) (rootElement s b) := by
  change rootElement r a * rootElement s b = rootElement s b * rootElement r a
  apply Subtype.ext
  apply Units.ext
  change Matrix.transvection r.row r.col a * Matrix.transvection s.row s.col b =
    Matrix.transvection s.row s.col b * Matrix.transvection r.row r.col a
  have hab : Matrix.single r.row r.col a * Matrix.single s.row s.col b = 0 :=
    Matrix.single_mul_single_of_ne (c := a) r.row r.col s.row hr b
  have hba : Matrix.single s.row s.col b * Matrix.single r.row r.col a = 0 :=
    Matrix.single_mul_single_of_ne (c := b) s.row s.col r.row hs a
  simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hab, hba, add_zero]
  abel

private theorem root_commutes_with_color (r : Root d) (c : Fin d)
    (h : r.row.val ≤ c.val ∧ c.val < r.col.val) (a b : ZMod m) :
    Commute (rootElement r a) (rootElement (simpleRoot c) b) := by
  apply rootElements_commute
  · intro he
    have hv : r.col.val = c.val := congrArg Fin.val he
    omega
  · intro he
    have hv : c.val + 1 = r.row.val := congrArg Fin.val he
    omega

private theorem rootElement_swap {i j k : Fin (d + 1)} (hij : i < j) (hjk : j < k)
    (a b : ZMod m) :
    rootElement ⟨(i, j), hij⟩ a * rootElement ⟨(j, k), hjk⟩ b =
      rootElement ⟨(i, k), hij.trans hjk⟩ (a * b) *
        rootElement ⟨(j, k), hjk⟩ b * rootElement ⟨(i, j), hij⟩ a := by
  rw [← rootElement_commutator hij hjk, commutatorElement_def]
  group

private theorem pair_normal_form (p : Adjacent d) (w : Word d) (hw : w.SupportedOn p.colors) :
    w.eval m =
      rootElement p.root (w.pairInventory p : ZMod m) *
        rootElement (simpleRoot p.second) (w.netInventory p.second : ZMod m) *
        rootElement (simpleRoot p.first) (w.netInventory p.first : ZMod m) := by
  let Z := rootElement (m := m) p.root
  let X := rootElement (m := m) (simpleRoot p.first)
  let Y := rootElement (m := m) (simpleRoot p.second)
  have hX (z x : ZMod m) : Commute (Z z) (X x) :=
    root_commutes_with_color p.root p.first (by
      change p.val.val ≤ p.val.val ∧ p.val.val < p.val.val + 1 + 1
      omega) z x
  have hY (z y : ZMod m) : Commute (Z z) (Y y) :=
    root_commutes_with_color p.root p.second (by
      change p.val.val ≤ p.val.val + 1 ∧ p.val.val + 1 < p.val.val + 1 + 1
      omega) z y
  have hXY (x y : ZMod m) : X x * Y y = Z (x * y) * Y y * X x :=
    rootElement_swap (simpleRoot p.first).property (simpleRoot p.second).property x y
  change w.eval m = Z (w.pairInventory p : ZMod m) *
    Y (w.netInventory p.second : ZMod m) * X (w.netInventory p.first : ZMod m)
  induction w with
  | nil => simp [Word.eval, Word.pairInventory, Word.netInventory, Word.project, Z, X, Y, rootElement_zero]
  | cons a w ih =>
    let e : ZMod m := (a.2 : ℤ)
    let z : ZMod m := Word.pairInventory w p
    let x : ZMod m := Word.netInventory w p.first
    let y : ZMod m := Word.netInventory w p.second
    have htail : Word.SupportedOn w p.colors :=
      fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hc : a.1 = p.first ∨ a.1 = p.second := by
      simpa [Adjacent.colors] using hw a (List.mem_cons_self ..)
    have hletter : generator m a.1 ^ (a.2 : ℤ) = rootElement (simpleRoot a.1) e :=
      (rootElement_one_zpow (simpleRoot a.1) (a.2 : ℤ)).symm
    change (generator m a.1 ^ (a.2 : ℤ)) * Word.eval w m = _
    rw [hletter, ih htail]
    rcases hc with h | h
    · simp only [Word.pairInventory_cons, Word.netInventory_cons, h, p.first_ne_second,
        ite_true, ite_false, zero_add, Int.cast_add, Int.cast_mul]
      change X e * (Z z * Y y * X x) = Z (e * y + z) * Y y * X (e + x)
      calc
        _ = (X e * Z z) * Y y * X x := by group
        _ = Z z * (X e * Y y) * X x := by rw [(hX z e).symm.eq]; group
        _ = (Z z * Z (e * y)) * Y y * (X e * X x) := by rw [hXY]; group
        _ = _ := by
          rw [show Z z * Z (e * y) = Z (z + e * y) from rootElement_mul _ _ _,
            show X e * X x = X (e + x) from rootElement_mul _ _ _, add_comm z (e * y)]
    · simp only [Word.pairInventory_cons, Word.netInventory_cons, h, p.first_ne_second.symm,
        ite_true, ite_false, zero_add, Int.cast_add]
      change Y e * (Z z * Y y * X x) = Z z * Y (e + y) * X x
      calc
        _ = (Y e * Z z) * Y y * X x := by group
        _ = Z z * (Y e * Y y) * X x := by rw [(hY z e).symm.eq]; group
        _ = _ := by rw [show Y e * Y y = Y (e + y) from rootElement_mul _ _ _]

/-- Two-color identities can be checked on the three integer inventories. -/
theorem eval_eq_of_pair_inventories (p : Adjacent d) (u v : Word d)
    (hu : u.SupportedOn p.colors) (hv : v.SupportedOn p.colors)
    (h₁ : u.netInventory p.first = v.netInventory p.first)
    (h₂ : u.netInventory p.second = v.netInventory p.second)
    (h₃ : u.pairInventory p = v.pairInventory p) : u.eval m = v.eval m := by
  rw [pair_normal_form p u hu, pair_normal_form p v hv, h₁, h₂, h₃]

theorem supported_of_literal_inventory (w : Word d) (s : Finset (Fin d))
    (h : ∀ c ∉ s, w.literalInventory c = 0) : w.SupportedOn s := by
  intro a ha
  by_contra hn
  have ha' : a ∈ w.project {a.1} := List.mem_filter.mpr ⟨ha, by simp⟩
  have hl : (w.project {a.1}).length = 0 := h _ hn
  simp [List.length_eq_zero_iff.mp hl] at ha'

private theorem positive_run (c : Fin d) (n : ℕ) : (Word.positiveRun c n).Positive := by
  intro a ha
  exact congrArg Prod.snd (List.eq_of_mem_replicate ha)

private theorem positive_append {w v : Word d} (hw : w.Positive) (hv : v.Positive) :
    Word.Positive (w ++ v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hw a) (hv a)

private theorem net_inventory_of_positive (w : Word d) (hw : w.Positive) (c : Fin d) :
    w.netInventory c = (w.literalInventory c : ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hpos : a.2 = 1 := hw a (List.mem_cons_self ..)
    have hw' : Word.Positive w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    rw [Word.netInventory_cons, Word.literalInventory_cons, ih hw', Nat.cast_add]
    by_cases hc : a.1 = c <;> simp [hpos, hc]

/-- Lemma 1. Positivity makes the literal inventory equal to the net inventory. -/
theorem lemma1 (p : Adjacent d) (a b C : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (_hC : C ≤ a * b) :
    ∃ A : Fin (C + 1) → Word d,
      IsCapacitySelector m p.root A ∧ (A 0).literalInventory = p.inventory a b ∧
        ∀ u c, (A u).netInventory c = (p.inventory a b c : ℤ) := by
  let X := Word.positiveRun p.first
  let Y := Word.positiveRun p.second
  let A (u : Fin (C + 1)) : Word d :=
    if u.val / b = a then X a ++ Y b
    else X (u.val / b) ++ Y (b - u.val % b) ++ X 1 ++ Y (u.val % b) ++ X (a - u.val / b - 1)
  have hb : 0 < b := _hb
  have hbound (u : Fin (C + 1)) : u.val ≤ a * b :=
    (Nat.le_of_lt_succ u.isLt).trans _hC
  have hquot (u : Fin (C + 1)) : u.val / b ≤ a :=
    (Nat.div_le_div_right (hbound u)).trans_eq (Nat.mul_div_cancel a hb)
  have hrem (u : Fin (C + 1)) : u.val % b < b := Nat.mod_lt _ hb
  have hdecomp (u : Fin (C + 1)) : u.val / b * b + u.val % b = u.val := by
    simpa only [Nat.mul_comm (u.val / b) b] using Nat.div_add_mod u.val b
  have hLiteral (u : Fin (C + 1)) (c : Fin d) : (A u).literalInventory c = p.inventory a b c := by
    have hfirst (n : ℕ) : (X n).literalInventory c = if c = p.first then n else 0 := by
      simp [X, Word.positiveRun, Word.literalInventory_replicate, eq_comm]
    have hsecond (n : ℕ) : (Y n).literalInventory c = if c = p.second then n else 0 := by
      simp [Y, Word.positiveRun, Word.literalInventory_replicate, eq_comm]
    have hq := hquot u
    have hr := hrem u
    dsimp only [A]
    split
    · simp only [Word.literalInventory_append, hfirst, hsecond, Adjacent.inventory]
      by_cases hc : c = p.first
      · simp [hc, p.first_ne_second]
      · simp [hc]
    · simp only [Word.literalInventory_append, hfirst, hsecond, Adjacent.inventory]
      by_cases hc : c = p.first
      · simp only [hc, p.first_ne_second, ite_true, ite_false, add_zero]
        omega
      · by_cases hd : c = p.second
        · simp only [hd, p.first_ne_second.symm, ite_true, ite_false, zero_add, add_zero]
          omega
        · simp [hc, hd]
  have hPositive (u : Fin (C + 1)) : (A u).Positive := by
    dsimp only [A]
    split
    · exact positive_append (positive_run _ _) (positive_run _ _)
    · exact positive_append (positive_append (positive_append (positive_append
        (positive_run _ _) (positive_run _ _)) (positive_run _ _)) (positive_run _ _)) (positive_run _ _)
  have hCount (u : Fin (C + 1)) (c : Fin d) : (A u).netInventory c = (p.inventory a b c : ℤ) := by
    rw [net_inventory_of_positive _ (hPositive u), hLiteral]
  have hPairs (u : Fin (C + 1)) : (A u).pairInventory p = (u.val : ℤ) := by
    have hne := p.first_ne_second
    have h := hdecomp u
    by_cases hu : u.val / b = a
    · have heq : u.val = a * b := by rw [hu] at h; have := hbound u; omega
      rw [show A u = X a ++ Y b from ite_eq_left hu, heq]
      simp [X, Y, Word.positiveRun, Word.pairInventory_append, Word.pairInventory_replicate,
        Word.netInventory_replicate]
    · have hr : u.val % b ≤ b := (hrem u).le
      have hcast : ((u.val / b : ℕ) : ℤ) * (b : ℤ) + (u.val % b : ℕ) = (u.val : ℤ) := by
        exact_mod_cast h
      calc
        _ = ((u.val / b : ℕ) : ℤ) * (b : ℤ) + (u.val % b : ℕ) := by
          rw [show A u = X (u.val / b) ++ Y (b - u.val % b) ++ X 1 ++ Y (u.val % b) ++
            X (a - u.val / b - 1) from ite_eq_right hu]
          simp only [X, Y, Word.positiveRun, Word.pairInventory_append, Word.pairInventory_replicate,
            Word.netInventory_append, Word.netInventory_replicate]
          simp [hne, hne.symm, Int.natCast_sub hr]
          ring
        _ = _ := hcast
  have hSupport (u : Fin (C + 1)) : (A u).SupportedOn p.colors := by
    apply supported_of_literal_inventory
    intro c hc
    have hf : c ≠ p.first := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    have hs : c ≠ p.second := fun h => hc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp [hLiteral, Adjacent.inventory, hf, hs]
  have hEval (u : Fin (C + 1)) : (A u).eval m =
      rootElement p.root (u.val : ZMod m) *
        rootElement (simpleRoot p.second) (b : ZMod m) * rootElement (simpleRoot p.first) (a : ZMod m) := by
    rw [pair_normal_form p _ (hSupport u), hPairs, hCount, hCount]
    simp [Adjacent.inventory, p.first_ne_second.symm]
  refine ⟨A, ⟨⟨fun u => funext (fun c => (hLiteral u c).trans (hLiteral 0 c).symm), ?_⟩,
    hPositive⟩, funext (hLiteral 0), hCount⟩
  intro u
  rw [hEval u, hEval 0]
  simp only [Fin.val_zero, Nat.cast_zero, rootElement_zero, one_mul]
  group

def binaryInventoryAdmissible (C : ℕ) (v : ℕ × ℕ) : Prop :=
  if C = 0 then v = (0, 0) else 0 < v.1 ∧ 0 < v.2 ∧ C ≤ v.1 * v.2

private theorem empty_capacity_selector (r : Root d) :
    IsCapacitySelector m r (fun _ : Fin (0 + 1) => ([] : Word d)) := by
  refine ⟨⟨fun _ => rfl, ?_⟩, fun _ => by simp [Word.Positive]⟩
  intro u
  simp [Word.eval, rootElement_zero]

theorem binarySelector_of_admissible (p : Adjacent d) (C : ℕ) (v : ℕ × ℕ)
    (h : binaryInventoryAdmissible C v) :
    ∃ A : Fin (C + 1) → Word d,
      IsCapacitySelector m p.root A ∧ (A 0).literalInventory = p.inventory v.1 v.2 := by
  by_cases hc : C = 0
  · subst C
    have hv : v = (0, 0) := by simpa [binaryInventoryAdmissible] using h
    subst v
    refine ⟨fun _ => [], empty_capacity_selector _, funext fun _ => ?_⟩
    simp [Word.literalInventory, Word.project, Adjacent.inventory]
  · obtain ⟨ha, hb, hab⟩ : 0 < v.1 ∧ 0 < v.2 ∧ C ≤ v.1 * v.2 := by
      simpa only [binaryInventoryAdmissible, ite_eq_right hc] using h
    obtain ⟨A, hA, hInventory, _⟩ := lemma1 p v.1 v.2 C ha hb hab
    exact ⟨A, hA, hInventory⟩

def paretoFrontier {α : Type*} [LE α] [DecidableRel (fun a b : α => a ≤ b)]
    (candidates : Finset α) : Finset α :=
  candidates.filter fun v => ∀ w ∈ candidates, w ≤ v → v ≤ w

/-- Definition 4. The finite set B(C) of coordinate-wise minimal binary inventories. -/
def binaryInventories (C : ℕ) : Finset (ℕ × ℕ) :=
  if C = 0 then {(0, 0)}
  else
    paretoFrontier (((Finset.Icc 1 C).product (Finset.Icc 1 C)).filter
      fun v => C ≤ v.1 * v.2)

private theorem minimalBinaryInventory_bounds (v : ℕ × ℕ)
    (hmin : Minimal (binaryInventoryAdmissible C) v) : v.1 ≤ C ∧ v.2 ≤ C := by
  by_cases hC : C = 0
  · have hv : v = (0, 0) := by simpa [binaryInventoryAdmissible, hC] using hmin.1
    simp [hv]
  · have hpos : 0 < v.1 ∧ 0 < v.2 ∧ C ≤ v.1 * v.2 := by
      simpa only [binaryInventoryAdmissible, ite_eq_right hC] using hmin.1
    have hCpos : 0 < C := Nat.pos_of_ne_zero hC
    constructor
    · by_contra! hv
      have hcap : binaryInventoryAdmissible C (C, v.2) := by
        simpa only [binaryInventoryAdmissible, ite_eq_right hC] using
          And.intro hCpos (And.intro hpos.2.1 (Nat.le_mul_of_pos_right C hpos.2.1))
      have hle : (C, v.2) ≤ v := ⟨hv.le, le_rfl⟩
      exact (not_le_of_gt hv) (hmin.2 hcap hle).1
    · by_contra! hv
      have hcap : binaryInventoryAdmissible C (v.1, C) := by
        simpa only [binaryInventoryAdmissible, ite_eq_right hC] using
          And.intro hpos.1 (And.intro hCpos (Nat.le_mul_of_pos_left C hpos.1))
      have hle : (v.1, C) ≤ v := ⟨le_rfl, hv.le⟩
      exact (not_le_of_gt hv) (hmin.2 hcap hle).2

theorem binaryInventories_spec (C : ℕ) (v : ℕ × ℕ) :
    v ∈ binaryInventories C ↔ Minimal (binaryInventoryAdmissible C) v := by
  by_cases hC : C = 0
  · simp only [binaryInventories, binaryInventoryAdmissible, ite_eq_left hC, Finset.mem_singleton,
      Minimal]
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ h _ => h.symm.le⟩
    · exact And.left
  · let candidates := ((Finset.Icc 1 C).product (Finset.Icc 1 C)).filter
        fun p => C ≤ p.1 * p.2
    have hmem (p : ℕ × ℕ) : p ∈ candidates ↔
        binaryInventoryAdmissible C p ∧ p.1 ≤ C ∧ p.2 ≤ C := by
      rw [binaryInventoryAdmissible, ite_eq_right hC]
      constructor
      · intro hp
        obtain ⟨hbox, hcap⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hbox
        obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
        obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
        exact ⟨⟨ha₁, hb₁, hcap⟩, ha₂, hb₂⟩
      · rintro ⟨⟨ha₁, hb₁, hcap⟩, ha₂, hb₂⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁, ha₂⟩,
            Finset.mem_Icc.mpr ⟨hb₁, hb₂⟩⟩, hcap⟩
    rw [binaryInventories, ite_eq_right hC]
    change v ∈ paretoFrontier candidates ↔ Minimal (binaryInventoryAdmissible C) v
    rw [paretoFrontier, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hmin⟩
      obtain ⟨hadm, hfirst, hsecond⟩ := (hmem v).mp hv
      refine ⟨hadm, ?_⟩
      intro p hp hpv
      exact hmin p ((hmem p).mpr ⟨hp, hpv.1.trans hfirst, hpv.2.trans hsecond⟩) hpv
    · intro hmin
      obtain ⟨hfirst, hsecond⟩ := minimalBinaryInventory_bounds v hmin
      exact ⟨(hmem v).mpr ⟨hmin.1, hfirst, hsecond⟩,
        fun p hp hpv => hmin.2 ((hmem p).mp hp).1 hpv⟩

theorem binaryInventory_bounds (v : ℕ × ℕ) (_hv : v ∈ binaryInventories C) :
    v.1 ≤ C ∧ v.2 ≤ C := by
  exact minimalBinaryInventory_bounds v ((binaryInventories_spec C v).mp _hv)

def reverseParameter (u : Fin (C + 1)) : Fin (C + 1) :=
  ⟨C - u.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

def rightLift (t : Triple d) (s : ℕ) (A : Fin (C + 1) → Word d)
    (u : Fin (C + 1)) : Word d :=
  A u ++ Word.positiveRun (t.color 2) s ++ A (reverseParameter u)

def leftLift (t : Triple d) (s : ℕ) (A : Fin (C + 1) → Word d)
    (u : Fin (C + 1)) : Word d :=
  A (reverseParameter u) ++ Word.positiveRun t.val s ++ A u

private theorem eval_positive_run (c : Fin d) (n : ℕ) :
    (Word.positiveRun c n).eval m = rootElement (simpleRoot c) (n : ZMod m) := by
  rw [Word.positiveRun, Word.eval, List.map_replicate, List.prod_replicate]
  simpa [generator, simpleRoot] using (rootElement_one_zpow (m := m) (simpleRoot c) (n : ℤ)).symm

private theorem selector_eval {ι : Type*} [Zero ι] {r : Root d} {f : ι → ZMod m}
    {A : ι → Word d} (h : IsSelector r f A) (u : ι) :
    (A u).eval m = rootElement r (f u) * (A 0).eval m :=
  mul_inv_eq_iff_eq_mul.mp (h.displacement u)

private theorem selector_between {ι : Type*} [Zero ι] {r : Root d} {f : ι → ZMod m}
    {A : ι → Word d} (h : IsSelector r f A) (u v : ι) :
    (A u).eval m * ((A v).eval m)⁻¹ = rootElement r (f u - f v) := by
  rw [selector_eval h u, selector_eval h v]
  calc
    _ = rootElement r (f u) * (rootElement r (f v))⁻¹ := by group
    _ = _ := by rw [rootElement_inv, rootElement_mul, sub_eq_add_neg]

private theorem capacity_selector_reverse {r : Root d} {A : Fin (C + 1) → Word d}
    (h : IsCapacitySelector m r A) (u : Fin (C + 1)) :
    (A (reverseParameter u)).eval m * ((A (reverseParameter 0)).eval m)⁻¹ =
      rootElement r (-(u.val : ZMod m)) := by
  rw [selector_between h.1]
  change rootElement r (((C - u.val : ℕ) : ZMod m) - ((C - 0 : ℕ) : ZMod m)) = _
  rw [Nat.sub_zero, Nat.cast_sub (Nat.le_of_lt_succ u.isLt)]
  congr 1
  ring

private theorem root_commutes_eval (r : Root d) (a : ZMod m) (w : Word d)
    (hw : ∀ l ∈ w, r.row.val ≤ l.1.val ∧ l.1.val < r.col.val) :
    Commute (rootElement r a) (w.eval m) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons l w ih =>
    have h : Commute (rootElement r a) (generator m l.1) :=
      root_commutes_with_color r l.1 (hw l (List.mem_cons_self ..)) a 1
    exact (h.zpow_right (l.2 : ℤ)).mul_right
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

private theorem pair_color_bounds (p : Adjacent d) {c : Fin d} (hc : c ∈ p.colors) :
    p.root.row.val ≤ c.val ∧ c.val < p.root.col.val := by
  have h : c = p.first ∨ c = p.second := by simpa [Adjacent.colors] using hc
  rcases h with rfl | rfl
  · change p.val.val ≤ p.val.val ∧ p.val.val < p.val.val + 1 + 1
    omega
  · change p.val.val ≤ p.val.val + 1 ∧ p.val.val + 1 < p.val.val + 1 + 1
    omega

private theorem root_commutes_pair_word (r : Root d) (p : Adjacent d)
    (hr : r.row.val ≤ p.root.row.val) (hc : p.root.col.val ≤ r.col.val)
    (a : ZMod m) (w : Word d) (hw : w.SupportedOn p.colors) :
    Commute (rootElement r a) (w.eval m) :=
  root_commutes_eval r a w fun l hl =>
    let b := pair_color_bounds p (hw l hl)
    ⟨hr.trans b.1, b.2.trans_le hc⟩

private theorem binary_selector_support (p : Adjacent d) {a b : ℕ} {A : Fin (C + 1) → Word d}
    (hA : IsCapacitySelector m p.root A) (hI : (A 0).literalInventory = p.inventory a b)
    (u : Fin (C + 1)) : (A u).SupportedOn p.colors := by
  apply supported_of_literal_inventory
  intro c hc
  have h₁ : c ≠ p.first := fun h => hc (h ▸ Finset.mem_insert_self _ _)
  have h₂ : c ≠ p.second := fun h => hc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [((hA.1.literal u).trans hI)]
  simp [Adjacent.inventory, h₁, h₂]

private theorem adjacent_inventory_terms (p : Adjacent d) (a b : ℕ) (c : Fin d) :
    p.inventory a b c = (if p.first = c then a else 0) + (if p.second = c then b else 0) := by
  by_cases hc : c = p.first
  · simp [Adjacent.inventory, hc, p.first_ne_second.symm]
  · by_cases hd : c = p.second
    · subst c
      simp [Adjacent.inventory, p.first_ne_second, p.first_ne_second.symm]
    · simp [Adjacent.inventory, hc, hd, Ne.symm hc, Ne.symm hd]

private theorem triple_inventory_terms (t : Triple d) (v : InventoryVector) (c : Fin d) :
    t.inventory v c =
      (if t.val = c then v 0 else 0) + (if t.color 1 = c then v 1 else 0) +
        (if t.color 2 = c then v 2 else 0) := by
  rw [Triple.inventory, Fin.sum_univ_three]
  rfl

/-- Lemma 2. Lift on the right by the third color. -/
theorem lemma2 (t : Triple d) (s a b : ℕ) (A : Fin (C + 1) → Word d) (_hs : 1 ≤ s)
    (_hA : IsCapacitySelector m t.firstPair.root A)
    (_hInventory : (A 0).literalInventory = t.firstPair.inventory a b) :
    IsMultiplierSelector m t.root s (rightLift t s A) ∧
      (rightLift t s A 0).literalInventory = t.inventory ![2 * a, 2 * b, s] := by
  have hI (u : Fin (C + 1)) : (rightLift t s A u).literalInventory = t.inventory ![2 * a, 2 * b, s] := by
    funext c
    simp only [rightLift, Word.literalInventory_append,
      (_hA.1.literal u).trans _hInventory, (_hA.1.literal (reverseParameter u)).trans _hInventory,
      Word.positiveRun, Word.literalInventory_replicate, adjacent_inventory_terms, triple_inventory_terms]
    change (if t.val = c then a else 0) + (if t.color 1 = c then b else 0) +
      (if t.color 2 = c then s else 0) +
        ((if t.val = c then a else 0) + (if t.color 1 = c then b else 0)) =
      (if t.val = c then 2 * a else 0) + (if t.color 1 = c then 2 * b else 0) +
        (if t.color 2 = c then s else 0)
    split_ifs <;> omega
  refine ⟨⟨⟨fun u => (hI u).trans (hI 0).symm, ?_⟩, ?_⟩, hI 0⟩
  · intro u
    let x := rootElement (m := m) t.firstPair.root
    let z := rootElement (m := m) (simpleRoot (t.color 2)) (s : ZMod m)
    let B := (A 0).eval m
    let e : ZMod m := u.val
    let F (v : Fin (C + 1)) := (A (reverseParameter v)).eval m
    have hB := binary_selector_support t.firstPair _hA _hInventory 0
    have hComm : Commute (x e) B :=
      root_commutes_pair_word t.firstPair.root t.firstPair le_rfl le_rfl e (A 0) hB
    have hcentral : Commute (rootElement t.root (e * (s : ZMod m))) B :=
      root_commutes_pair_word t.root t.firstPair le_rfl
        (by change t.val.val + 1 + 1 ≤ t.val.val + 2 + 1; omega) _ (A 0) hB
    have htransvection : ⁅x e, z⁆ = rootElement t.root (e * (s : ZMod m)) :=
      rootElement_commutator t.firstPair.root.property (simpleRoot (t.color 2)).property e (s : ZMod m)
    simp only [rightLift, Word.eval_append, eval_positive_run]
    change ((A u).eval m * z * F u) * (B * z * F 0)⁻¹ =
      rootElement t.root ((s : ZMod m) * e)
    have hAu : (A u).eval m = x e * B := selector_eval _hA.1 u
    rw [hAu]
    calc
      _ = x e * B * z * (F u * (F 0)⁻¹) * z⁻¹ * B⁻¹ := by group
      _ = x e * B * z * x (-e) * z⁻¹ * B⁻¹ := by rw [capacity_selector_reverse _hA]
      _ = B * ⁅x e, z⁆ * B⁻¹ := by
        rw [commutatorElement_def, show (x e)⁻¹ = x (-e) from rootElement_inv _ _, hComm.eq]
        group
      _ = rootElement t.root (e * (s : ZMod m)) := by
        rw [htransvection, hcentral.symm.eq]
        group
      _ = _ := congrArg (rootElement t.root) (mul_comm _ _)
  · intro u
    exact positive_append (positive_append (_hA.2 u) (positive_run _ _)) (_hA.2 (reverseParameter u))

/-- Remark 2. Lift on the left by the first color. -/
theorem remark2 (t : Triple d) (s a b : ℕ) (A : Fin (C + 1) → Word d) (_hs : 1 ≤ s)
    (_hA : IsCapacitySelector m t.lastPair.root A)
    (_hInventory : (A 0).literalInventory = t.lastPair.inventory b a) :
    IsMultiplierSelector m t.root s (leftLift t s A) ∧
      (leftLift t s A 0).literalInventory = t.inventory ![s, 2 * b, 2 * a] := by
  have hI (u : Fin (C + 1)) : (leftLift t s A u).literalInventory = t.inventory ![s, 2 * b, 2 * a] := by
    funext c
    simp only [leftLift, Word.literalInventory_append,
      (_hA.1.literal u).trans _hInventory, (_hA.1.literal (reverseParameter u)).trans _hInventory,
      Word.positiveRun, Word.literalInventory_replicate, adjacent_inventory_terms, triple_inventory_terms]
    change (if t.color 1 = c then b else 0) + (if t.color 2 = c then a else 0) +
      (if t.val = c then s else 0) +
        ((if t.color 1 = c then b else 0) + (if t.color 2 = c then a else 0)) =
      (if t.val = c then s else 0) + (if t.color 1 = c then 2 * b else 0) +
        (if t.color 2 = c then 2 * a else 0)
    split_ifs <;> omega
  refine ⟨⟨⟨fun u => (hI u).trans (hI 0).symm, ?_⟩, ?_⟩, hI 0⟩
  · intro u
    let x := rootElement (m := m) t.lastPair.root
    let z := rootElement (m := m) (simpleRoot t.val) (s : ZMod m)
    let B := (A 0).eval m
    let e : ZMod m := u.val
    let F (v : Fin (C + 1)) := (A (reverseParameter v)).eval m
    have hF := binary_selector_support t.lastPair _hA _hInventory (reverseParameter 0)
    have hrev : F u = x (-e) * F 0 :=
      mul_inv_eq_iff_eq_mul.mp (capacity_selector_reverse _hA u)
    have hComm : Commute (x (-e)) (F 0) :=
      root_commutes_pair_word t.lastPair.root t.lastPair le_rfl le_rfl (-e) _ hF
    have hcentral : Commute (rootElement t.root ((s : ZMod m) * e)) (F 0) :=
      root_commutes_pair_word t.root t.lastPair (by change t.val.val ≤ t.val.val + 1; omega)
        le_rfl _ _ hF
    have htransvection' : ⁅z, x (-e)⁆ = rootElement t.root ((s : ZMod m) * (-e)) :=
      rootElement_commutator (simpleRoot t.val).property t.lastPair.root.property (s : ZMod m) (-e)
    have htransvection : ⁅x (-e), z⁆ = rootElement t.root ((s : ZMod m) * e) := by
      rw [← commutatorElement_inv, htransvection', rootElement_inv, mul_neg, neg_neg]
    simp only [leftLift, Word.eval_append, eval_positive_run]
    change (F u * z * (A u).eval m) * (F 0 * z * B)⁻¹ =
      rootElement t.root ((s : ZMod m) * e)
    have hAu : (A u).eval m = x e * B := selector_eval _hA.1 u
    rw [hrev, hAu]
    calc
      _ = x (-e) * F 0 * z * x e * z⁻¹ * (F 0)⁻¹ := by group
      _ = F 0 * ⁅x (-e), z⁆ * (F 0)⁻¹ := by
        rw [commutatorElement_def, show (x (-e))⁻¹ = x e from by
          rw [show (x (-e))⁻¹ = x (-(-e)) from rootElement_inv _ _, neg_neg], hComm.eq]
        group
      _ = _ := by
        rw [htransvection, hcentral.symm.eq]
        group
  · intro u
    exact positive_append (positive_append (_hA.2 (reverseParameter u)) (positive_run _ _)) (_hA.2 u)

def combinedWord {M s : ℕ} (hs : 0 < s) (P : Fin (M / s + 1) → Word d)
    (Q : Fin (s - 1 + 1) → Word d) (u : Fin (M + 1)) : Word d :=
  let high := P ⟨u.val / s, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ u.isLt))⟩
  if 1 < s then
    high ++ Q ⟨u.val % s, by
      have := Nat.mod_lt u.val hs
      omega⟩
  else high

private theorem combinedWord_baseline {M s : ℕ} (hs : 0 < s)
    (P : Fin (M / s + 1) → Word d) (Q : Fin (s - 1 + 1) → Word d) :
    combinedWord hs P Q 0 = if 1 < s then P 0 ++ Q 0 else P 0 := by
  simp [combinedWord]

private theorem root_commutes_triple_word (t : Triple d) (a : ZMod m) (w : Word d)
    (hw : w.SupportedOn t.colors) : Commute (rootElement t.root a) (w.eval m) := by
  apply root_commutes_eval
  intro l hl
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hw l hl)
  rw [← hk]
  have hlt := k.isLt
  change t.val.val ≤ t.val.val + k.val ∧ t.val.val + k.val < t.val.val + 2 + 1
  omega

/-- Corollary 1. Combine the high and low digits to obtain a height-three selector. -/
theorem corollary1 (t : Triple d) {M s : ℕ} (hs : 0 < s) (_hsM : s ≤ M)
    (P : Fin (M / s + 1) → Word d) (Q : Fin (s - 1 + 1) → Word d)
    (_hP : IsMultiplierSelector m t.root s P)
    (_hQ : IsCapacitySelector m t.root Q)
    (_hPColors : ∀ u, (P u).SupportedOn t.colors)
    (_hQColors : ∀ u, (Q u).SupportedOn t.colors) :
    IsCapacitySelector m t.root (combinedWord hs P Q) := by
  let high (u : Fin (M + 1)) : Fin (M / s + 1) :=
    ⟨u.val / s, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ u.isLt))⟩
  let low (u : Fin (M + 1)) : Fin (s - 1 + 1) :=
    ⟨u.val % s, by have := Nat.mod_lt u.val hs; omega⟩
  have hW (u : Fin (M + 1)) : combinedWord hs P Q u =
      if 1 < s then P (high u) ++ Q (low u) else P (high u) := rfl
  by_cases h : 1 < s
  · have hWord (u : Fin (M + 1)) : combinedWord hs P Q u = P (high u) ++ Q (low u) := by
      rw [hW, ite_eq_left h]
    have hbase : combinedWord hs P Q 0 = P 0 ++ Q 0 := by
      rw [combinedWord_baseline, ite_eq_left h]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u
      funext c
      rw [hWord u, hbase, Word.literalInventory_append, Word.literalInventory_append,
        _hP.1.literal (high u), _hQ.1.literal (low u)]
    · intro u
      let a : ZMod m := (high u).val
      let b : ZMod m := (low u).val
      have hcentral : Commute (rootElement t.root b) ((P (high u)).eval m) :=
        root_commutes_triple_word t b _ (_hPColors _)
      rw [hWord u, hbase, Word.eval_append, Word.eval_append]
      change ((P (high u)).eval m * (Q (low u)).eval m) *
        ((P 0).eval m * (Q 0).eval m)⁻¹ = rootElement t.root (u.val : ZMod m)
      calc
        _ = (P (high u)).eval m * ((Q (low u)).eval m * ((Q 0).eval m)⁻¹) *
            ((P 0).eval m)⁻¹ := by group
        _ = (P (high u)).eval m * rootElement t.root b * ((P 0).eval m)⁻¹ := by
          rw [_hQ.1.displacement (low u)]
        _ = rootElement t.root b * ((P (high u)).eval m * ((P 0).eval m)⁻¹) := by
          rw [hcentral.symm.eq, mul_assoc]
        _ = _ := by
          rw [_hP.1.displacement (high u), rootElement_mul]
          congr 1
          change ((low u).val : ZMod m) + (s : ZMod m) * ((high u).val : ZMod m) = (u.val : ZMod m)
          rw [← Nat.cast_mul, ← Nat.cast_add]
          exact congrArg (fun n : ℕ => (n : ZMod m))
            ((Nat.add_comm _ _).trans (Nat.div_add_mod u.val s))
    · intro u
      rw [hWord]
      exact positive_append (_hP.2 _) (_hQ.2 _)
  · have hs₁ : s = 1 := by omega
    have hWord (u : Fin (M + 1)) : combinedWord hs P Q u = P (high u) := by
      rw [hW, ite_eq_right h]
    have hbase : combinedWord hs P Q 0 = P 0 := by rw [combinedWord_baseline, ite_eq_right h]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u
      rw [hWord u, hbase]
      exact _hP.1.literal _
    · intro u
      rw [hWord u, hbase, _hP.1.displacement (high u)]
      congr 1
      simp [hs₁, high]
    · intro u
      rw [hWord u]
      exact _hP.2 _

inductive LiftDirection where
  | right
  | left
  deriving DecidableEq

/-- The four inventory vectors following Corollary 1. -/
def combinedInventory (s : ℕ) (ab pr : ℕ × ℕ)
    (high low : LiftDirection) : InventoryVector :=
  let (a, b) := ab
  let (p, r) := pr
  let extra := if 1 < s then 1 else 0
  match high, low with
  | .right, .right => ![2 * (a + p), 2 * (b + r), s + extra]
  | .right, .left => ![2 * a + extra, 2 * (b + r), s + 2 * p]
  | .left, .right => ![s + 2 * p, 2 * (b + r), 2 * a + extra]
  | .left, .left => ![s + extra, 2 * (b + r), 2 * (a + p)]

private def liftInventory (s a b : ℕ) (dir : LiftDirection) : InventoryVector :=
  match dir with
  | .right => ![2 * a, 2 * b, s]
  | .left => ![s, 2 * b, 2 * a]

private theorem lift_selector_from_pair (t : Triple d) (s C : ℕ) (v : ℕ × ℕ)
    (dir : LiftDirection) (hs : 1 ≤ s) (hv : binaryInventoryAdmissible C v) :
    ∃ A : Fin (C + 1) → Word d, IsMultiplierSelector m t.root s A ∧
      (A 0).literalInventory = t.inventory (liftInventory s v.1 v.2 dir) := by
  cases dir with
  | right =>
    obtain ⟨A, hA, hI⟩ := binarySelector_of_admissible t.firstPair C v hv
    exact ⟨rightLift t s A, lemma2 t s v.1 v.2 A hs hA hI⟩
  | left =>
    have hv' : binaryInventoryAdmissible C (v.2, v.1) := by
      by_cases hc : C = 0
      · have hz : v = (0, 0) := by simpa [binaryInventoryAdmissible, hc] using hv
        simp [binaryInventoryAdmissible, hc, hz]
      · simp only [binaryInventoryAdmissible, ite_eq_right hc] at hv ⊢
        exact ⟨hv.2.1, hv.1, by simpa only [Nat.mul_comm] using hv.2.2⟩
    obtain ⟨A, hA, hI⟩ := binarySelector_of_admissible t.lastPair C (v.2, v.1) hv'
    exact ⟨leftLift t s A, remark2 t s v.1 v.2 A hs hA hI⟩

private theorem supported_of_triple_inventory (t : Triple d) (w : Word d) (v : InventoryVector)
    (h : w.literalInventory = t.inventory v) : w.SupportedOn t.colors := by
  apply supported_of_literal_inventory
  intro c hc
  rw [h, Triple.inventory_eq_zero_outside _ _ hc]

private theorem triple_inventory_add (t : Triple d) (v w : InventoryVector) :
    t.inventory (fun k => v k + w k) = fun c => t.inventory v c + t.inventory w c := by
  funext c
  simp only [triple_inventory_terms]
  split_ifs <;> omega

/-- The inventory construction also works for admissible pairs outside B(C). -/
theorem corollary1_inventory (t : Triple d) (M s : ℕ) (ab pr : ℕ × ℕ)
    (high low : LiftDirection) (_hs : 1 ≤ s) (_hsM : s ≤ M)
    (_hab : binaryInventoryAdmissible (M / s) ab)
    (_hpr : binaryInventoryAdmissible (s - 1) pr) :
    ∃ A : Fin (M + 1) → Word d,
      IsCapacitySelector m t.root A ∧
        (A 0).literalInventory = t.inventory (combinedInventory s ab pr high low) := by
  obtain ⟨a, b⟩ := ab
  obtain ⟨p, r⟩ := pr
  obtain ⟨P, hP, hPI⟩ := lift_selector_from_pair (m := m) t s (M / s) (a, b) high _hs _hab
  obtain ⟨Q, hQ, hQI⟩ := lift_selector_from_pair (m := m) t 1 (s - 1) (p, r) low le_rfl _hpr
  have hQ' : IsCapacitySelector m t.root Q := by
    simpa only [IsCapacitySelector, IsMultiplierSelector, Nat.cast_one, one_mul] using hQ
  have hPS (u : Fin (M / s + 1)) : (P u).SupportedOn t.colors :=
    supported_of_triple_inventory t _ _ ((hP.1.literal u).trans hPI)
  have hQS (u : Fin (s - 1 + 1)) : (Q u).SupportedOn t.colors :=
    supported_of_triple_inventory t _ _ ((hQ.1.literal u).trans hQI)
  refine ⟨combinedWord _hs P Q, corollary1 t _hs _hsM P Q hP hQ' hPS hQS, ?_⟩
  rw [combinedWord_baseline]
  by_cases h : 1 < s
  · rw [ite_eq_left h]
    have hv : combinedInventory s (a, b) (p, r) high low =
        fun k => liftInventory s a b high k + liftInventory 1 p r low k := by
      cases high <;> cases low <;> funext k <;> fin_cases k <;>
        simp [combinedInventory, liftInventory, h, Nat.mul_add, Nat.add_comm]
    funext c
    rw [Word.literalInventory_append, hPI, hQI, hv, triple_inventory_add]
  · rw [ite_eq_right h, hPI]
    have hs₁ : s = 1 := by omega
    have hpr : (p, r) = (0, 0) := by simpa [binaryInventoryAdmissible, hs₁] using _hpr
    have hp : p = 0 := congrArg Prod.fst hpr
    have hr : r = 0 := congrArg Prod.snd hpr
    have hv : combinedInventory s (a, b) (p, r) high low = liftInventory s a b high := by
      cases high <;> cases low <;> funext k <;> fin_cases k <;>
        simp [combinedInventory, liftInventory, h, hp, hr]
    rw [hv]

def candidateInventories (M : ℕ) : Finset InventoryVector :=
  (Finset.Icc 1 M).biUnion fun s =>
    (binaryInventories (M / s)).biUnion fun ab =>
      (binaryInventories (s - 1)).biUnion fun pr =>
        {combinedInventory s ab pr .right .right, combinedInventory s ab pr .right .left,
          combinedInventory s ab pr .left .right, combinedInventory s ab pr .left .left}

/-- The set P₃(M) defined after Corollary 1. -/
def paretoInventories (M : ℕ) : Finset InventoryVector :=
  paretoFrontier (candidateInventories M)

theorem paretoInventory_selector (t : Triple d) (M : ℕ) (v : InventoryVector)
    (_hv : v ∈ paretoInventories M) :
    ∃ A : Fin (M + 1) → Word d,
      IsCapacitySelector m t.root A ∧ (A 0).literalInventory = t.inventory v := by
  have hv : v ∈ candidateInventories M := (Finset.mem_filter.mp _hv).1
  obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨ab, hab, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨pr, hpr, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨hs₁, hsM⟩ := Finset.mem_Icc.mp hs
  have hab' := ((binaryInventories_spec _ _).mp hab).1
  have hpr' := ((binaryInventories_spec _ _).mp hpr).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact corollary1_inventory t M s ab pr .right .right hs₁ hsM hab' hpr'
  · exact corollary1_inventory t M s ab pr .right .left hs₁ hsM hab' hpr'
  · exact corollary1_inventory t M s ab pr .left .right hs₁ hsM hab' hpr'
  · exact corollary1_inventory t M s ab pr .left .left hs₁ hsM hab' hpr'

def Root.signMultiplier (r : Root d) (signs : Fin d → ℤˣ) : ℤˣ :=
  ∏ c ∈ r.colors, signs c

private def colorPrefix (i : Fin (d + 1)) : Finset (Fin d) :=
  Finset.univ.filter fun c => c.val < i.val

private def prefixSign (signs : Fin d → ℤˣ) (i : Fin (d + 1)) : ℤˣ :=
  ∏ c ∈ colorPrefix i, signs c

/-- The diagonal entries are successive products of the color signs. -/
def signDiagonal (m : ℕ) (signs : Fin d → ℤˣ) : SquareMatrix d m :=
  Matrix.diagonal fun i =>
    (↑(∏ c ∈ Finset.univ.filter (fun c : Fin d => c.val < i.val), signs c) : ℤ)

private theorem signDiagonal_eq (signs : Fin d → ℤˣ) :
    signDiagonal m signs = Matrix.diagonal (fun i => ((prefixSign signs i : ℤ) : ZMod m)) := rfl

private theorem signCast_mul_self (s : ℤˣ) :
    ((s : ℤ) : ZMod m) * ((s : ℤ) : ZMod m) = 1 := by
  simpa only [Int.cast_mul, Int.cast_one] using
    congrArg (fun a : ℤ => (a : ZMod m)) (Int.units_coe_mul_self s)

theorem signDiagonal_mul_self (signs : Fin d → ℤˣ) :
    signDiagonal m signs * signDiagonal m signs = 1 := by
  simp only [signDiagonal_eq, Matrix.diagonal_mul_diagonal, signCast_mul_self, Matrix.diagonal_one]

private theorem prefixSign_mul_rootSign (signs : Fin d → ℤˣ) (r : Root d) :
    prefixSign signs r.row * r.signMultiplier signs = prefixSign signs r.col := by
  have hdisjoint : Disjoint (colorPrefix r.row) r.colors := by
    refine Finset.disjoint_left.mpr ?_
    intro c hprefix hroot
    simp only [colorPrefix, Root.colors, Finset.mem_filter, Finset.mem_univ, true_and]
      at hprefix hroot
    omega
  have hunion : colorPrefix r.row ∪ r.colors = colorPrefix r.col := by
    ext c
    simp only [colorPrefix, Root.colors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hlt : r.row.val < r.col.val := r.property
    omega
  simp only [prefixSign, Root.signMultiplier]
  rw [← Finset.prod_union hdisjoint, hunion]

theorem signDiagonal_entry (signs : Fin d → ℤˣ) (A : SquareMatrix d m) (r : Root d) :
    (signDiagonal m signs * A * signDiagonal m signs) r.row r.col =
      ((r.signMultiplier signs : ℤ) : ZMod m) * A r.row r.col := by
  have hsign :
      ((prefixSign signs r.row : ℤ) : ZMod m) * ((prefixSign signs r.col : ℤ) : ZMod m) =
        ((r.signMultiplier signs : ℤ) : ZMod m) := by
    rw [← prefixSign_mul_rootSign signs r, Units.val_mul, Int.cast_mul,
      ← mul_assoc, signCast_mul_self, one_mul]
  simp only [signDiagonal_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_right_comm, hsign]

private theorem signDiagonal_transvection (signs : Fin d → ℤˣ) (r : Root d) (a : ZMod m) :
    signDiagonal m signs * Matrix.transvection r.row r.col a * signDiagonal m signs =
      Matrix.transvection r.row r.col (((r.signMultiplier signs : ℤ) : ZMod m) * a) := by
  have hsign :
      ((prefixSign signs r.row : ℤ) : ZMod m) * ((prefixSign signs r.col : ℤ) : ZMod m) =
        ((r.signMultiplier signs : ℤ) : ZMod m) := by
    rw [← prefixSign_mul_rootSign signs r, Units.val_mul, Int.cast_mul,
      ← mul_assoc, signCast_mul_self, one_mul]
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, mul_one, signDiagonal_mul_self]
  congr 1
  ext i j
  simp only [signDiagonal_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [mul_right_comm, hsign]
  · simp

theorem sign_conjugation (signs : Fin d → ℤˣ) :
    ∃ φ : MulAut (Unitriangular d m),
      (∀ g, matrix (φ g) = signDiagonal m signs * matrix g * signDiagonal m signs) ∧
      ∀ (r : Root d) (a : ZMod m),
        φ (rootElement r a) = rootElement r (((r.signMultiplier signs : ℤ) : ZMod m) * a) := by
  let Δ : MatrixGroup d m :=
    ⟨signDiagonal m signs, signDiagonal m signs,
      signDiagonal_mul_self signs, signDiagonal_mul_self signs⟩
  let conj := MulAut.conj Δ
  have conj_root (r : Root d) (a : ZMod m) :
      conj (r.transvection a) = r.transvection (((r.signMultiplier signs : ℤ) : ZMod m) * a) := by
    apply Units.ext
    exact signDiagonal_transvection signs r a
  have conj_preserves : unitriangularSubgroup d m ≤
      (unitriangularSubgroup d m).comap conj.toMonoidHom := by
    unfold unitriangularSubgroup
    apply (Subgroup.closure_le _).2
    rintro _ ⟨⟨r, a⟩, rfl⟩
    change conj (r.transvection a) ∈ unitriangularSubgroup d m
    rw [conj_root]
    exact (rootElement r _).property
  have conj_twice (g : MatrixGroup d m) : conj (conj g) = g := by
    change Δ * (Δ * g * Δ⁻¹) * Δ⁻¹ = g
    have hinv : Δ⁻¹ = Δ := Units.ext rfl
    have hsq : Δ * Δ = 1 := Units.ext (signDiagonal_mul_self signs)
    rw [hinv]
    calc
      Δ * (Δ * g * Δ) * Δ = (Δ * Δ) * g * (Δ * Δ) := by simp only [mul_assoc]
      _ = g := by rw [hsq, one_mul, mul_one]
  let φ : MulAut (Unitriangular d m) :=
    { toFun := fun g => ⟨conj g.val, conj_preserves g.property⟩
      invFun := fun g => ⟨conj g.val, conj_preserves g.property⟩
      left_inv := fun g => Subtype.ext (conj_twice g.val)
      right_inv := fun g => Subtype.ext (conj_twice g.val)
      map_mul' := fun g h => Subtype.ext (conj.map_mul g.val h.val) }
  exact ⟨φ, fun _ => rfl, fun r a => Subtype.ext (conj_root r a)⟩

theorem changeSigns_inventory (w : Word d) (hw : w.Positive)
    (signs : Fin d → ℤˣ) (c : Fin d) :
    (w.changeSigns signs).literalInventory c = w.literalInventory c ∧
      (w.changeSigns signs).netInventory c = (signs c : ℤ) * (w.literalInventory c : ℤ) := by
  have hproject : (w.changeSigns signs).project {c} = (w.project {c}).changeSigns signs := by
    simp only [Word.project, Word.changeSigns, List.filter_map, Function.comp_def]
  have hmap : (w.project {c}).map (fun a => ((signs a.1 * a.2 : ℤˣ) : ℤ)) =
      (w.project {c}).map (Function.const _ (signs c : ℤ)) := by
    apply List.map_congr_left
    intro a ha
    have ha' : a ∈ w ∧ decide (a.1 ∈ ({c} : Finset (Fin d))) = true := List.mem_filter.mp ha
    have hc : a.1 = c := by simpa using ha'.2
    rw [hc, hw a ha'.1, mul_one]
    rfl
  constructor
  · unfold Word.literalInventory
    rw [hproject, Word.changeSigns, List.length_map]
  · unfold Word.netInventory
    rw [hproject, Word.changeSigns, List.map_map]
    simp only [Function.comp_def, hmap, List.map_const, List.sum_replicate, nsmul_eq_mul,
      Word.literalInventory]
    exact mul_comm _ _

/-- Lemma 5. Fixed color signs preserve the inventory and multiply the displacement. -/
theorem lemma5 {ι : Type*} [Zero ι] (r : Root d) (parameter : ι → ZMod m)
    (A : ι → Word d) (_hA : IsPositiveSelector r parameter A) (signs : Fin d → ℤˣ) :
    IsSelector r (fun u => ((r.signMultiplier signs : ℤ) : ZMod m) * parameter u)
        (fun u => (A u).changeSigns signs) ∧
      ∀ u c, ((A u).changeSigns signs).literalInventory c = (A 0).literalInventory c ∧
        ((A u).changeSigns signs).netInventory c =
          (signs c : ℤ) * ((A 0).literalInventory c : ℤ) := by
  obtain ⟨φ, _, hroot⟩ := sign_conjugation (m := m) signs
  have hgenerator (c : Fin d) : φ (generator m c) = generator m c ^ (signs c : ℤ) := by
    let simpleRoot : Root d := ⟨(c.castSucc, c.succ), by
      change c.val < c.val + 1
      omega⟩
    have hcolors : simpleRoot.colors = {c} := by
      ext k
      simp only [Root.colors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (c.val ≤ k.val ∧ k.val < c.val + 1) ↔ k = c
      rw [← Fin.val_inj]
      omega
    change φ (rootElement simpleRoot (1 : ZMod m)) =
      rootElement simpleRoot (1 : ZMod m) ^ (signs c : ℤ)
    rw [hroot, Root.signMultiplier, hcolors, Finset.prod_singleton, mul_one]
    rcases Int.units_eq_one_or (signs c) with h | h <;> simp [h, rootElement_inv]
  have heval (w : Word d) : (w.changeSigns signs).eval m = φ (w.eval m) := by
    induction w with
    | nil => exact (map_one φ).symm
    | cons a w ih =>
      change (generator m a.1 ^ ((signs a.1 * a.2 : ℤˣ) : ℤ)) * (Word.changeSigns w signs).eval m =
        φ ((generator m a.1 ^ (a.2 : ℤ)) * Word.eval w m)
      rw [map_mul, map_zpow, hgenerator, Units.val_mul, zpow_mul, ih]
  have hinventory (u : ι) (c : Fin d) :
      ((A u).changeSigns signs).literalInventory c = (A 0).literalInventory c ∧
      ((A u).changeSigns signs).netInventory c =
        (signs c : ℤ) * ((A 0).literalInventory c : ℤ) := by
    simpa only [_hA.1.literal u] using changeSigns_inventory (A u) (_hA.2 u) signs c
  refine ⟨⟨?_, ?_⟩, hinventory⟩
  · intro u
    funext c
    exact (hinventory u c).1.trans (hinventory 0 c).1.symm
  · intro u
    rw [heval, heval, ← map_inv, ← map_mul, _hA.1.displacement u, hroot]

/-- Lemma 5 for a finite capacity. A negative multiplier reverses the list and its baseline. -/
theorem signed_capacity_selector_reindex (r : Root d) (A : Fin (C + 1) → Word d)
    (hA : IsCapacitySelector m r A) (signs : Fin d → ℤˣ) :
    ∃ e : Equiv.Perm (Fin (C + 1)),
      IsSelector r (fun u => (u.val : ZMod m)) (fun u => (A (e u)).changeSigns signs) := by
  let B (u : Fin (C + 1)) := (A u).changeSigns signs
  have hB : IsSelector r (fun u => ((r.signMultiplier signs : ℤ) : ZMod m) * (u.val : ZMod m)) B :=
    (lemma5 r (fun u : Fin (C + 1) => (u.val : ZMod m)) A hA signs).1
  rcases Int.units_eq_one_or (r.signMultiplier signs) with hsign | hsign
  · refine ⟨Equiv.refl _, ?_⟩
    simpa [hsign, B] using hB
  · have hrev (u : Fin (C + 1)) : (Fin.revPerm u).val = C - u.val := by
      change u.rev.val = C - u.val
      rw [Fin.val_rev, Nat.succ_sub_succ_eq_sub]
    refine ⟨Fin.revPerm, ⟨?_, ?_⟩⟩
    · intro u
      exact (hB.literal (Fin.revPerm u)).trans (hB.literal (Fin.revPerm 0)).symm
    · intro u
      change (B (Fin.revPerm u)).eval m * ((B (Fin.revPerm 0)).eval m)⁻¹ =
        rootElement r (u.val : ZMod m)
      calc
        _ = ((B (Fin.revPerm u)).eval m * ((B 0).eval m)⁻¹) *
            ((B (Fin.revPerm 0)).eval m * ((B 0).eval m)⁻¹)⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
        _ = rootElement r (u.val : ZMod m) := by
          rw [hB.displacement (Fin.revPerm u), hB.displacement (Fin.revPerm 0),
            rootElement_inv, rootElement_mul]
          simp only [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
            hrev, Fin.val_zero, Nat.sub_zero, Nat.cast_sub (Nat.le_of_lt_succ u.isLt), neg_neg]
          congr 1
          ring

/-- Reindexing by the inverse sign gives parameter u for a family on all residues. -/
theorem signed_selector_reindex (r : Root d) (A : ZMod m → Word d)
    (_hA : IsPositiveSelector r id A) (signs : Fin d → ℤˣ) :
    ∃ e : ZMod m ≃ ZMod m, e 0 = 0 ∧
      IsSelector r id (fun u => (A (e u)).changeSigns signs) := by
  let s : ZMod m := ((r.signMultiplier signs : ℤ) : ZMod m)
  have hs : s * s = 1 := signCast_mul_self _
  have hinv (a : ZMod m) : s * (s * a) = a := by rw [← mul_assoc, hs, one_mul]
  let e : ZMod m ≃ ZMod m := ⟨fun a => s * a, fun a => s * a, hinv, hinv⟩
  have he0 : e 0 = 0 := mul_zero s
  have h := (lemma5 r id A _hA signs).1
  refine ⟨e, he0, ⟨?_, ?_⟩⟩
  · intro u
    simpa only [he0] using h.literal (e u)
  · intro u
    change ((A (e u)).changeSigns signs).eval m * (((A (e 0)).changeSigns signs).eval m)⁻¹ =
      rootElement r u
    rw [he0, h.displacement (e u)]
    change rootElement r (s * (s * u)) = rootElement r u
    rw [hinv]

end UnitriangularModularDiameter
