module

public import ExactDiameters.Symmetry
public import ExactDiameters.Coordinates
import Mathlib.Tactic.Ring

/-!
# Inserting both outer generators in size five

A two-color word specifies the middle three-by-three block. There is one gap
before its first letter, one after its last, and one between each consecutive
pair. Powers of the two outer generators in those gaps determine the outer row,
outer column and their common corner.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

open FixedModulus.Binary

variable {m : ℕ}

abbrev Gap (w : Word 2) := Fin (w.length + 1)

/-- The middle product strictly between two insertions, indexed by gaps. -/
def between (m : ℕ) (w : Word 2) (i j : Gap w) : SquareMatrix 2 m :=
  matrix (Word.eval ((w.drop i.val).take (j.val - i.val)) m)

/-- The two powers in one gap commute. Only a left insertion strictly
before a right insertion can contribute to the corner. -/
def corner (w : Word 2) (a b : Gap w → ZMod m) : ZMod m :=
  ∑ i, ∑ j, if i < j then a i * b j * between m w i j 0 2 else 0

/-- Cost of the middle word and shortest signed runs at both ends. -/
def cost (w : Word 2) (a b : Gap w → ZMod m) : ℕ :=
  w.length + ∑ i, ((a i).valMinAbs.natAbs + (b i).valMinAbs.natAbs)

/-- Simultaneous equations for the middle block, three row entries,
three column entries and the corner. Each pair of powers uses the same gaps. -/
structure Fits (g : Unitriangular 4 m) (w : Word 2) (a b : Gap w → ZMod m) : Prop where
  middle : ∀ i j : Fin 3,
    matrix g i.succ.castSucc j.succ.castSucc = matrix (w.eval m) i j
  row : ∀ j : Fin 3, matrix g 0 j.succ.castSucc =
    ∑ i, a i * matrix (Word.eval (w.drop i.val) m) 0 j
  column : ∀ i : Fin 3, matrix g i.succ.castSucc 4 =
    ∑ j, b j * matrix (Word.eval (w.take j.val) m) i 2
  topRight : matrix g 0 4 = corner w a b

/-- The gap at zero is still empty. All positive gaps have already been filled. -/
private structure Tail (g : Unitriangular 4 m) (w : Word 2) (a b : Gap w → ZMod m) : Prop where
  middle : ∀ i j : Fin 3,
    matrix g i.succ.castSucc j.succ.castSucc = matrix (w.eval m) i j
  row : ∀ j : Fin 3, matrix g 0 j.succ.castSucc =
    ∑ i : Fin w.length, a i.succ * matrix (Word.eval (w.drop i.succ.val) m) 0 j
  column : ∀ i : Fin 3, matrix g i.succ.castSucc 4 =
    ∑ j : Fin w.length, b j.succ * matrix (Word.eval (w.take j.succ.val) m) i 2
  topRight : matrix g 0 4 =
    ∑ i : Fin w.length, ∑ j : Fin w.length,
      if i < j then a i.succ * b j.succ * between m w i.succ j.succ 0 2 else 0

private theorem empty_tail (a b : Gap [] → ZMod m) :
    Tail 1 [] a b where
  middle i j := by
    change (1 : SquareMatrix 4 m) i.succ.castSucc j.succ.castSucc = (1 : SquareMatrix 2 m) i j
    simp [Matrix.one_apply]
  row j := by
    let _ : IsEmpty (Fin ([] : Word 2).length) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Finset.sum_of_isEmpty]
    exact Matrix.one_apply_ne ((show ∀ j : Fin 3, (0 : Fin 5) ≠ j.succ.castSucc by decide) j)
  column i := by
    let _ : IsEmpty (Fin ([] : Word 2).length) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Finset.sum_of_isEmpty]
    exact Matrix.one_apply_ne (Fin.castSucc_lt_last i.succ).ne
  topRight := by
    let _ : IsEmpty (Fin ([] : Word 2).length) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Finset.sum_of_isEmpty]
    exact Matrix.one_apply_ne (by decide)

private theorem inner_step (c : Fin 2) (s : ℤˣ) (g : Unitriangular 4 m) (i : Fin 3) (j : Fin 5) :
    matrix (X c.succ.castSucc (s : ℤ) * g) i.succ.castSucc j = matrix g i.succ.castSucc j +
      if i = c.castSucc then ((s : ℤ) : ZMod m) * matrix g c.succ.succ.castSucc j else 0 := by
  rw [row_update]
  have he : i.succ.castSucc = c.succ.castSucc.castSucc ↔ i = c.castSucc := by
    revert c i
    decide
  simp only [he]
  rfl

private theorem prepend {w : Word 2} {g : Unitriangular 4 m} (c : Fin 2) (s : ℤˣ)
    (a b : Gap ((c,s)::w) → ZMod m)
    (h : Fits g w (fun i => a i.succ) (fun j => b j.succ)) :
    Tail (X c.succ.castSucc (s : ℤ) * g) ((c,s)::w) a b where
  middle i j := by
    change _ = matrix (X c (s : ℤ) * w.eval m) i j
    rw [inner_step, h.middle, h.middle, row_update]
  row j := by
    have hn : (0 : Fin 5) ≠ c.succ.castSucc.castSucc :=
      (show ∀ c : Fin 2, (0 : Fin 5) ≠ c.succ.castSucc.castSucc by decide) c
    rw [row_update, ite_eq_right hn, add_zero, h.row]
    rfl
  column i := by
    rw [inner_step, h.column, h.column]
    change _ = ∑ j : Gap w,
      b j.succ * matrix (X c (s : ℤ) * Word.eval (w.take j.val) m) i 2
    simp_rw [row_update]
    by_cases he : i = c.castSucc
    · simp [he, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    · simp [he]
  topRight := by
    have hn : (0 : Fin 5) ≠ c.succ.castSucc.castSucc :=
      (show ∀ c : Fin 2, (0 : Fin 5) ≠ c.succ.castSucc.castSucc by decide) c
    rw [row_update, ite_eq_right hn, add_zero, h.topRight]
    simp only [corner, between, Fin.val_succ, Nat.add_sub_add_right, List.drop_succ_cons]
    rfl

/-- The new first gap contributes a multiple of the accumulated last
column to the corner. The last generator in that gap has no cross term. -/
private theorem fill {w : Word 2} {a b : Gap w → ZMod m} {g : Unitriangular 4 m}
    (h : Tail g w a b) :
    Fits (X 3 (b 0).valMinAbs * (X 0 (a 0).valMinAbs * g)) w a b where
  middle i j := by
    have hi : i.succ.castSucc ≠ (0 : Fin 4).castSucc := by revert i; decide
    have hj : j.succ.castSucc < (3 : Fin 4).succ := Fin.castSucc_lt_last _
    rw [row_update, matrix_of_lt _ hj, mul_zero, ite_self, add_zero, row_update,
      ite_eq_right hi, add_zero, h.middle]
  row j := by
    rw [row_update, ite_eq_right (by decide), add_zero, row_update, ite_eq_left (by decide),
      ZMod.coe_valMinAbs, h.row, Fin.sum_univ_succ, add_comm]
    change a 0 * matrix g (0 : Fin 3).succ.castSucc j.succ.castSucc + _ = _
    rw [h.middle]
    rfl
  column i := by
    have hi : i.succ.castSucc ≠ (0 : Fin 4).castSucc := by revert i; decide
    have he : i.succ.castSucc = (3 : Fin 4).castSucc ↔ i = 2 := by revert i; decide
    rw [row_update, show (4 : Fin 5) = (3 : Fin 4).succ by rfl, matrix_diagonal,
      mul_one, ZMod.coe_valMinAbs, row_update, ite_eq_right hi, add_zero]
    change matrix g i.succ.castSucc 4 + _ = _
    rw [h.column, Fin.sum_univ_succ, add_comm]
    have hid : matrix (Word.eval (w.take (0 : Gap w).val) m) i 2 =
        if i = 2 then 1 else 0 := by
      change matrix (Word.eval (w.take 0) m) i 2 = _
      rw [List.take_zero]
      exact Matrix.one_apply
    simp only [he, hid, mul_ite, mul_one, mul_zero]
  topRight := by
    rw [row_update, ite_eq_right (by decide), add_zero, row_update, ite_eq_left (by decide),
      ZMod.coe_valMinAbs, h.topRight, corner, Fin.sum_univ_succ, add_comm]
    change a 0 * matrix g (0 : Fin 3).succ.castSucc 4 + _ = _
    rw [h.column]
    congr 1
    · rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [lt_self_iff_false, ite_false, zero_add, Fin.succ_pos, ite_true, between,
        Fin.val_zero, List.drop_zero, Nat.sub_zero, mul_assoc]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp only [Fin.not_lt_zero, ite_false, zero_add, Fin.succ_lt_succ_iff]

private theorem run_exists (i : Fin 4) (z : ℤ) :
    ∃ w : Word 4, w.eval m = X i z ∧ w.length = z.natAbs := by
  rcases Int.natAbs_eq z with h | h
  · refine ⟨List.replicate z.natAbs (i,1), ?_, List.length_replicate⟩
    simp only [Word.eval, List.map_replicate, List.prod_replicate, Units.val_one, zpow_one]
    exact (zpow_natCast _ _).symm.trans (congrArg (generator m i ^ ·) h.symm)
  · refine ⟨List.replicate z.natAbs (i,-1), ?_, List.length_replicate⟩
    simp only [Word.eval, List.map_replicate, List.prod_replicate, Units.val_neg, Units.val_one,
      zpow_neg, zpow_one, inv_pow]
    unfold X
    conv => rhs; rw [h, zpow_neg, zpow_natCast]

private theorem construct (w : Word 2) (a b : Gap w → ZMod m) :
    ∃ v : Word 4, Fits (v.eval m) w a b ∧ v.length = cost w a b := by
  induction w with
  | nil =>
    obtain ⟨l,hl,ll⟩ := run_exists (m := m) 0 (a 0).valMinAbs
    obtain ⟨r,hr,lr⟩ := run_exists (m := m) 3 (b 0).valMinAbs
    refine ⟨r ++ l, ?_, ?_⟩
    · rw [Word.eval_append, hl, hr]
      simpa only [mul_one] using fill (empty_tail a b)
    · rw [List.length_append, ll, lr, cost, Fin.sum_univ_succ]
      simp [add_comm]
  | cons letter w ih =>
    obtain ⟨c,s⟩ := letter
    obtain ⟨v,hv,lv⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
    obtain ⟨l,hl,ll⟩ := run_exists (m := m) 0 (a 0).valMinAbs
    obtain ⟨r,hr,lr⟩ := run_exists (m := m) 3 (b 0).valMinAbs
    refine ⟨r ++ (l ++ ((c.succ.castSucc,s) :: v)), ?_, ?_⟩
    · rw [Word.eval_append, Word.eval_append, hl, hr]
      exact fill (prepend c s a b hv)
    · rw [List.length_append, List.length_append, List.length_cons, ll, lr, lv]
      unfold cost
      conv => rhs; rhs; rw [Fin.sum_univ_succ]
      conv => rhs; lhs; rw [List.length_cons]
      exact (show ∀ x y n t : ℕ, y + (x + (n + t + 1)) = n + 1 + (x + y + t)
          by intros; omega) (a 0).valMinAbs.natAbs (b 0).valMinAbs.natAbs w.length
        (∑ i : Gap w, ((a i.succ).valMinAbs.natAbs + (b i.succ).valMinAbs.natAbs))

/-- Inserting the indicated runs gives a word of the stated cost. -/
theorem realize {g : Unitriangular 4 m} {w : Word 2}
    {a b : Gap w → ZMod m} (h : Fits g w a b) :
    ∃ v : Word 4, v.eval m = g ∧ v.length = cost w a b := by
  obtain ⟨v,hv,hl⟩ := construct w a b
  refine ⟨v,ext_upper ?_,hl⟩
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
  | cast i =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.lastCases with
        | last => exact hv.topRight.trans h.topRight.symm
        | cast j => exact (hv.row j).trans (h.row j).symm
      | succ i =>
        cases j using Fin.lastCases with
        | last => exact (hv.column i).trans (h.column i).symm
        | cast j => exact (hv.middle i j).trans (h.middle i j).symm

end UnitriangularModularDiameter.Exact.Insertion
