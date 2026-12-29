module

public import PairColumns
meta import PairColumns
public import ExactDiameters.Exclusions.ColumnSearch
meta import ExactDiameters.Exclusions.Shortlex
public import ExactDiameters.Coordinates
import Mathlib.Tactic.FinCases

/-! # Two-column obstructions in size six

The finite conditions on the coding and the inverse witnesses are checked
for each modulus. The distance and search arguments work uniformly. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PairColumns

open FixedModulus FixedModulus.Binary ColumnSearch

set_option autoImplicit false

abbrev G (m : ℕ) := Unitriangular 5 (m+1)
abbrev Rows (m : ℕ) := Fin 6 → Pair m

variable {m : ℕ} {enc : Encoding m}

def shape (i : ℕ) (x : Pair m) : Prop :=
  (i = 4 → x.1 = 1) ∧ (i = 5 → x = (0,1))

instance (i : ℕ) (x : Pair m) : Decidable (shape i x) := by unfold shape; infer_instance

def projection (g : G m) : Rows m := fun i => (matrix g i 4, matrix g i 5)

structure Sound (enc : Encoding m) : Prop where
  digit : ∀ (i : Fin 6) (x : Pair m), code enc i.val x < radix i.val
  step : ∀ (i : Color) (x y : Pair m) (s : R m), shape i.val x → shape (i.val+1) y →
    s = 1 ∨ s = -1 → ∃ b : Bool, code enc i.val (add x y s) =
      changeRow enc i.val (code enc i.val x) (code enc (i.val+1) y) (if b then -1 else 1)
  start : key enc (projection 1) = 0

theorem mod8_sound : Sound mod8 := by
  constructor
  · native_decide
  · native_decide
  · decide +kernel

theorem mod9_sound : Sound mod9 := by
  constructor
  · native_decide
  · native_decide
  · decide +kernel

variable (h : Sound enc)

include h in
private theorem key_lt (x : Rows m) : key enc x < size := by
  have ha : code enc 0 (x 0) < 41 := h.digit 0 _
  have hb : code enc 1 (x 1) < 41 := h.digit 1 _
  have hc : code enc 2 (x 2) < 41 := h.digit 2 _
  have hd : code enc 3 (x 3) < 41 := h.digit 3 _
  have he : code enc 4 (x 4) < 9 := h.digit 4 _
  unfold key size
  omega

private theorem jump_eq (k : ℕ) (i : Color) (b : Bool) :
    let t := k / weight i.val
    let x := t % radix i.val
    let y := (t / radix i.val) % radix (i.val+1)
    jump (table enc) k i b = k - weight i.val * x +
      weight i.val * changeRow enc i.val x y (if b then -1 else 1) := by
  intro t x y
  let j := t % (radix i.val * radix (i.val+1))
  have hr : 0 < radix i.val * radix (i.val+1) :=
    (by decide : ∀ i : Color, 0 < radix i.val * radix (i.val+1)) i
  have hj : j < 1681 := (Nat.mod_lt _ hr).trans_le
    ((by decide : ∀ i : Color, radix i.val * radix (i.val+1) ≤ 1681) i)
  have hx : j % radix i.val = x := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hy : j / radix i.val = y := by
    unfold j y
    exact Nat.mod_mul_right_div_self _ _ _
  cases b <;> simp only [jump, Bool.false_eq_true, ↓reduceIte, table,
    Vector.getElem_ofFn] <;> rw [Nat.mod_eq_of_lt hj, hx, hy]

include h in
private theorem place (x : Rows m) (i : Color) :
    let t := key enc x / weight i.val
    t % radix i.val = code enc i.val (x i.castSucc) ∧
      (t / radix i.val) % radix (i.val+1) = code enc (i.val+1) (x i.succ) := by
  have ha : code enc 0 (x 0) < 41 := h.digit 0 _
  have hb : code enc 1 (x 1) < 41 := h.digit 1 _
  have hc : code enc 2 (x 2) < 41 := h.digit 2 _
  have hd : code enc 3 (x 3) < 41 := h.digit 3 _
  have he : code enc 4 (x 4) < 9 := h.digit 4 _
  have hf : code enc 5 (x 5) < 1 := h.digit 5 _
  fin_cases i
  · change key enc x / 1 % 41 = code enc 0 (x 0) ∧
        key enc x / 1 / 41 % 41 = code enc 1 (x 1)
    unfold key
    omega
  · change key enc x / 41 % 41 = code enc 1 (x 1) ∧
        key enc x / 41 / 41 % 41 = code enc 2 (x 2)
    unfold key
    omega
  · change key enc x / 1681 % 41 = code enc 2 (x 2) ∧
        key enc x / 1681 / 41 % 41 = code enc 3 (x 3)
    unfold key
    omega
  · change key enc x / 68921 % 41 = code enc 3 (x 3) ∧
        key enc x / 68921 / 41 % 9 = code enc 4 (x 4)
    unfold key
    omega
  · change key enc x / 2825761 % 9 = code enc 4 (x 4) ∧
        key enc x / 2825761 / 9 % 1 = code enc 5 (x 5)
    unfold key
    omega

private theorem credit (x : Rows m) :
    key enc x = ∑ i : Color, weight i.val * code enc i.val (x i.castSucc) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change key enc x = 1 * code enc 0 (x 0) + (41 * code enc 1 (x 1) + (1681 * code enc 2 (x 2) +
    (68921 * code enc 3 (x 3) + 2825761 * code enc 4 (x 4))))
  simp [key, add_assoc]

include h in
private theorem neighbor (x y : Rows m) (i : Color)
    (he : ∀ j, j ≠ i.castSucc → y j = x j) (b : Bool)
    (hm : code enc i.val (y i.castSucc) =
      changeRow enc i.val (code enc i.val (x i.castSucc)) (code enc (i.val+1) (x i.succ))
        (if b then -1 else 1)) :
    key enc y = jump (table enc) (key enc x) i b := by
  obtain ⟨hx,hy⟩ := place h x i
  rw [jump_eq, hx, hy, ← hm, credit, credit]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (f := fun j : Color => weight j.val * code enc j.val (x j.castSucc))
      _ (Finset.mem_univ i), Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [he _ (by simpa using (Finset.mem_erase.mp hj).1 : j.castSucc ≠ i.castSucc)]

private theorem valid_at {a : ByteArray} {n : ℕ} (h : valid (table enc) a n = true) :
    dist a 0 = 0 ∧ ∀ k < n, validAt (table enc) a k = true := by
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

include h in
private theorem edge {a : ByteArray} (ha : valid (table enc) a size = true) (x : Rows m)
    (i : Color) (b : Bool) : dist a (key enc x) ≤ dist a (jump (table enc) (key enc x) i b) + 1 := by
  have ht := (valid_at ha).2 _ (key_lt h x)
  simp only [validAt, Bool.and_eq_true] at ht
  have h : safe (table enc) a (key enc x) i = true := by
    obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := ht
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at h
  cases b
  · exact h.1
  exact h.2

private theorem shaped (g : G m) (i : Fin 6) : shape i.val (projection g i) := by
  constructor
  · intro h
    obtain rfl : i = 4 := Fin.ext h
    exact matrix_diagonal g 4
  · intro h
    obtain rfl : i = 5 := Fin.ext h
    unfold projection
    rw [matrix_of_lt _ (by decide : (4 : Fin 6) < 5), matrix_diagonal]
    rfl

def residue (t : ℤˣ) : R m := ((t : ℤ) : ZMod (m+1))

private theorem unit_sign (t : ℤˣ) : residue (m := m) t = 1 ∨ residue (m := m) t = -1 := by
  change ((t : ℤ) : ZMod (m+1)) = 1 ∨ ((t : ℤ) : ZMod (m+1)) = -1
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp

include h in
private theorem payment {a : ByteArray} (ha : valid (table enc) a size = true)
    (g : G m) (i : Color) (t : ℤˣ) :
    dist a (key enc (projection g)) ≤ dist a (key enc (projection (X i (t : ℤ) * g))) + 1 := by
  have he (j : Fin 6) (h : j ≠ i.castSucc) :
      projection (X i (t : ℤ) * g) j = projection g j := by
    simp [projection, row_update, h]
  have hm : projection (X i (t : ℤ) * g) i.castSucc =
      add (projection g i.castSucc) (projection g i.succ) (residue t) := by
    simp only [projection, row_update, ↓reduceIte]; rfl
  obtain ⟨b,hb⟩ := h.step i _ _ _ (shaped g i.castSucc) (shaped g i.succ) (unit_sign t)
  rw [neighbor h _ _ i he b (by rw [hm]; exact hb)]
  exact edge h ha _ _ _

include h in
theorem projection_lower {a : ByteArray} (ha : valid (table enc) a size = true) (g : G m) :
    dist a (key enc (projection g)) ≤ wordLength g := by
  obtain ⟨w, rfl, hw⟩ := shortest_word g
  rw [← hw]
  clear hw
  induction w with
  | nil =>
    have h0 := h.start
    change dist a (key enc (projection (1 : G m))) ≤ 0
    rw [h0, (valid_at ha).1]
  | cons l w ih =>
    obtain ⟨i,t⟩ := l
    have h := payment h ha (X i (t : ℤ) * Word.eval w (m+1)) i (-t)
    rw [Units.val_neg] at h
    simp only [X, zpow_neg, inv_mul_cancel_left] at h
    exact le_trans h (Nat.succ_le_succ ih)

include h in
private theorem row_lower {a : ByteArray} (ha : valid (table enc) a size = true) (g : G m) :
    dist a (key enc (row (pack g))) ≤ wordLength g := by
  have he : row (pack g) = projection g := by
    funext i
    simp only [row, pack, Vector.getElem_ofFn, projection]
    rfl
  rw [he]
  exact projection_lower h ha _

include h in
private theorem reverse_lower {a : ByteArray} (ha : valid (table enc) a size = true) (g : G m) :
    dist a (key enc (reversedRow (pack g))) ≤ wordLength g := by
  obtain ⟨w, hw, _⟩ := shortest_word g
  let y := (reflectedWord w).eval (m+1)
  have he : matrix y = reflect (matrix g) := by rw [← hw]; exact reflect_eval _
  have hx : reversedRow (pack g) = projection y := by
    funext i
    simp only [reversedRow, pack, Vector.getElem_ofFn, projection, he]
    fin_cases i <;> rfl
  rw [hx, ← length_reflect he]
  exact projection_lower h ha _

include h in
private theorem rules {a : ByteArray} (ha : valid (table enc) a size = true) :
    Rules (check enc a) (fun b => dist a (key enc (row b)))
      (fun b => dist a (key enc (reversedRow b))) := by
  refine ⟨row_lower h ha, reverse_lower h ha, ?_, ?_⟩
  · intro mask last prev
    have h0 := (wordLength_le_iff (1 : G m) 0).mpr ⟨[], rfl, le_rfl⟩
    have hz := Nat.eq_zero_of_le_zero ((row_lower h ha 1).trans h0)
    have hr := Nat.eq_zero_of_le_zero ((reverse_lower h ha 1).trans h0)
    rw [pack_one] at hz hr
    rw [check]
    simp [hz, hr]
    rfl
  · intro k mask last prev b c
    rw [check]
    rfl

include h in
theorem excludes {g : G m} {depth budget : ℕ} {b c : Mat m}
    (hg : pack g = b) (hi : pack g⁻¹ = c)
    (hc : certificate enc b c budget depth = true) : Excludes g budget := by
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp hc
  exact ColumnSearch.excludes (rules h ha) hg hi hc

end UnitriangularModularDiameter.Exact.PairColumns
