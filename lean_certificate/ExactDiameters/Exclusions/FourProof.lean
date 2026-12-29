module

public import FourColumns
meta import FourColumns
meta import ExactDiameters.Exclusions.Shortlex
public import ExactDiameters.Exclusions.ColumnSearch
public import ExactDiameters.Coordinates
import Mathlib.Tactic.FinCases

/-! # The three-column obstruction modulo four

Changing the sign of a free row does not change the unordered pair of
neighbor classes. The local inequalities on those pairs give a lower bound
for every word. We apply the same bound in all four orientations. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FourColumns

open FixedModulus FixedModulus.Binary ColumnSearch

set_option autoImplicit false

abbrev G := Unitriangular 6 4
abbrev Rows := Fin 7 → Triple

def shape (i : ℕ) (x : Triple) : Prop :=
  (i = 4 → x.1 = 1) ∧ (i = 5 → x.1 = 0 ∧ x.2.1 = 1) ∧
  (i = 6 → x = (0,0,1))

instance (i : ℕ) (x : Triple) : Decidable (shape i x) := by unfold shape; infer_instance

private theorem local_move (i : Color) (x y : Triple) (s : R)
    (hx : shape i.val x) (hy : shape (i.val+1) y) (hs : s = 1 ∨ s = -1) :
    ∃ b : Bool, code i.val (add x y s) =
      changeRow i.val (code i.val x) (code (i.val+1) y) (if b then -1 else 1) := by
  revert i x y s
  native_decide

private theorem digits : ∀ (i : Fin 7) (x : Triple), code i.val x < radix i.val := by
  native_decide

private theorem key_lt (x : Rows) : key x < size := by
  have ha := digits 0 (x 0)
  have hb := digits 1 (x 1)
  have hc := digits 2 (x 2)
  have hd := digits 3 (x 3)
  have he := digits 4 (x 4)
  have hf := digits 5 (x 5)
  change code 0 (x 0) < 36 at ha
  change code 1 (x 1) < 36 at hb
  change code 2 (x 2) < 36 at hc
  change code 3 (x 3) < 36 at hd
  change code 4 (x 4) < 16 at he
  change code 5 (x 5) < 4 at hf
  unfold key size
  omega

private theorem jump_eq (k : ℕ) (i : Color) (b : Bool) :
    let t := k / weight i.val
    let x := t % radix i.val
    let y := (t / radix i.val) % radix (i.val+1)
    jump k i b = k - weight i.val * x +
      weight i.val * changeRow i.val x y (if b then -1 else 1) := by
  intro t x y
  let j := t % (radix i.val * radix (i.val+1))
  have hr : 0 < radix i.val * radix (i.val+1) :=
    (by decide : ∀ i : Color, 0 < radix i.val * radix (i.val+1)) i
  have hj : j < 1296 := (Nat.mod_lt _ hr).trans_le
    ((by decide : ∀ i : Color, radix i.val * radix (i.val+1) ≤ 1296) i)
  have hx : j % radix i.val = x := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hy : j / radix i.val = y := by
    unfold j y
    exact Nat.mod_mul_right_div_self _ _ _
  cases b <;> simp only [jump, Bool.false_eq_true, ↓reduceIte, positive, negative, changes,
    Vector.getElem_ofFn] <;> rw [Nat.mod_eq_of_lt hj, hx, hy]

private theorem place (x : Rows) (i : Color) :
    let t := key x / weight i.val
    t % radix i.val = code i.val (x i.castSucc) ∧
      (t / radix i.val) % radix (i.val+1) = code (i.val+1) (x i.succ) := by
  have ha : code 0 (x 0) < 36 := digits 0 _
  have hb : code 1 (x 1) < 36 := digits 1 _
  have hc : code 2 (x 2) < 36 := digits 2 _
  have hd : code 3 (x 3) < 36 := digits 3 _
  have he : code 4 (x 4) < 16 := digits 4 _
  have hf : code 5 (x 5) < 4 := digits 5 _
  have hg : code 6 (x 6) < 1 := digits 6 _
  fin_cases i
  · change key x / 1 % 36 = code 0 (x 0) ∧
        key x / 1 / 36 % 36 = code 1 (x 1)
    unfold key
    omega
  · change key x / 36 % 36 = code 1 (x 1) ∧
        key x / 36 / 36 % 36 = code 2 (x 2)
    unfold key
    omega
  · change key x / 1296 % 36 = code 2 (x 2) ∧
        key x / 1296 / 36 % 36 = code 3 (x 3)
    unfold key
    omega
  · change key x / 46656 % 36 = code 3 (x 3) ∧
        key x / 46656 / 36 % 16 = code 4 (x 4)
    unfold key
    omega
  · change key x / 1679616 % 16 = code 4 (x 4) ∧
        key x / 1679616 / 16 % 4 = code 5 (x 5)
    unfold key
    omega
  · change key x / 26873856 % 4 = code 5 (x 5) ∧
        key x / 26873856 / 4 % 1 = code 6 (x 6)
    unfold key
    omega

private theorem credit (x : Rows) :
    key x = ∑ i : Color, weight i.val * code i.val (x i.castSucc) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change key x = 1 * code 0 (x 0) + (36 * code 1 (x 1) + (1296 * code 2 (x 2) +
    (46656 * code 3 (x 3) + (1679616 * code 4 (x 4) + 26873856 * code 5 (x 5)))))
  simp [key, add_assoc]

private theorem neighbor (x y : Rows) (i : Color)
    (he : ∀ j, j ≠ i.castSucc → y j = x j) (b : Bool)
    (hm : code i.val (y i.castSucc) =
      changeRow i.val (code i.val (x i.castSucc)) (code (i.val+1) (x i.succ))
        (if b then -1 else 1)) :
    key y = jump (key x) i b := by
  obtain ⟨hx,hy⟩ := place x i
  rw [jump_eq, hx, hy, ← hm, credit, credit]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (f := fun j : Color => weight j.val * code j.val (x j.castSucc))
      _ (Finset.mem_univ i), Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [he _ (by simpa using (Finset.mem_erase.mp hj).1 : j.castSucc ≠ i.castSucc)]

private theorem valid_at {a : ByteArray} {n : ℕ} (h : valid a n = true) :
    dist a 0 = 0 ∧ ∀ k < n, validAt a k = true := by
  induction n with
  | zero => exact ⟨of_decide_eq_true h, by simp⟩
  | succ n ih =>
    rw [valid, Bool.and_eq_true] at h
    obtain ⟨hz,hs⟩ := ih h.2
    refine ⟨hz, ?_⟩
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hl
    · exact h.1
    exact hs k hl

private theorem edge {a : ByteArray} (ha : valid a size = true) (x : Rows)
    (i : Color) (b : Bool) : dist a (key x) ≤ dist a (jump (key x) i b) + 1 := by
  have ht := (valid_at ha).2 _ (key_lt x)
  simp only [validAt, Bool.and_eq_true] at ht
  have h : safe a (key x) i = true := by
    obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := ht
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at h
  cases b
  · exact h.1
  exact h.2

def projection (g : G) : Rows :=
  fun i => (matrix g i 4, matrix g i 5, matrix g i 6)

private theorem shaped (g : G) (i : Fin 7) : shape i.val (projection g i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain rfl : i = 4 := Fin.ext h
    exact matrix_diagonal g 4
  · intro h
    obtain rfl : i = 5 := Fin.ext h
    exact ⟨matrix_of_lt _ (by decide : (4 : Fin 7) < 5), matrix_diagonal g 5⟩
  · intro h
    obtain rfl : i = 6 := Fin.ext h
    unfold projection
    rw [matrix_of_lt _ (by decide : (4 : Fin 7) < 6),
      matrix_of_lt _ (by decide : (5 : Fin 7) < 6), matrix_diagonal]
    rfl

def residue (t : ℤˣ) : R := ((t : ℤ) : ZMod 4)

private theorem unit_sign (t : ℤˣ) : residue t = 1 ∨ residue t = -1 := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> decide

private theorem payment {a : ByteArray} (ha : valid a size = true)
    (g : G) (i : Color) (t : ℤˣ) :
    dist a (key (projection g)) ≤ dist a (key (projection (X i (t : ℤ) * g))) + 1 := by
  have he (j : Fin 7) (h : j ≠ i.castSucc) :
      projection (X i (t : ℤ) * g) j = projection g j := by
    simp [projection, row_update, h]
  have hm : projection (X i (t : ℤ) * g) i.castSucc =
      add (projection g i.castSucc) (projection g i.succ) (residue t) := by
    simp only [projection, row_update, ↓reduceIte]; rfl
  obtain ⟨b,hb⟩ := local_move i _ _ _ (shaped g i.castSucc) (shaped g i.succ) (unit_sign t)
  rw [neighbor _ _ i he b (by rw [hm]; exact hb)]
  exact edge ha _ _ _

theorem projection_lower {a : ByteArray} (ha : valid a size = true) (g : G) :
    dist a (key (projection g)) ≤ wordLength g := by
  obtain ⟨w, rfl, hw⟩ := shortest_word g
  rw [← hw]
  clear hw
  induction w with
  | nil =>
    have h : key (projection 1) = 0 := by decide +kernel
    change dist a (key (projection 1)) ≤ 0
    rw [h, (valid_at ha).1]
  | cons l w ih =>
    obtain ⟨i,t⟩ := l
    have h := payment ha (X i (t : ℤ) * Word.eval w 4) i (-t)
    rw [Units.val_neg] at h
    simp only [X, zpow_neg, inv_mul_cancel_left] at h
    exact le_trans h (Nat.succ_le_succ ih)

private theorem row_lower {a : ByteArray} (ha : valid a size = true) (g : G) :
    dist a (key (row (pack g))) ≤ wordLength g := by
  have he : row (pack g) = projection g := by
    funext i
    simp only [row, pack, Vector.getElem_ofFn, projection]
    rfl
  rw [he]
  exact projection_lower ha _

private theorem reverse_lower {a : ByteArray} (ha : valid a size = true) (g : G) :
    dist a (key (reversedRow (pack g))) ≤ wordLength g := by
  obtain ⟨w, hw, _⟩ := shortest_word g
  let y := (reflectedWord w).eval 4
  have he : matrix y = reflect (matrix g) := by rw [← hw]; exact reflect_eval _
  have hx : reversedRow (pack g) = projection y := by
    funext i
    simp only [reversedRow, pack, Vector.getElem_ofFn, projection, he]
    fin_cases i <;> rfl
  rw [hx, ← length_reflect he]
  exact projection_lower ha _

private theorem rules {a : ByteArray} (ha : valid a size = true) :
    Rules (check a) (fun b => dist a (key (row b)))
      (fun b => dist a (key (reversedRow b))) := by
  refine ⟨row_lower ha, reverse_lower ha, ?_, ?_⟩
  · intro mask last prev
    have h0 := (wordLength_le_iff (1 : G) 0).mpr ⟨[], rfl, le_rfl⟩
    have hz := Nat.eq_zero_of_le_zero ((row_lower ha 1).trans h0)
    have hr := Nat.eq_zero_of_le_zero ((reverse_lower ha 1).trans h0)
    rw [pack_one] at hz hr
    rw [check]
    simp [hz, hr]
  · intro k mask last prev b c
    rw [check]
    rfl

theorem excludes {g : G} {depth : ℕ} (hg : pack g = witness) (hi : pack g⁻¹ = witness)
    (hc : certificate depth = true) : Excludes g 28 := by
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp hc
  exact ColumnSearch.excludes (rules ha) hg hi hc

end UnitriangularModularDiameter.Exact.FourColumns
