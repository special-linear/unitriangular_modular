module

public import ExactDiameters.Exclusions.MixedEncoding
import Mathlib.Tactic.FinCases

/-! # The projected distance is a lower bound for signed word length -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.MixedColumns

open FixedModulus FixedModulus.Binary

set_option autoImplicit false

private theorem key_lt (x : Rows) : key x < size := by
  have ha : code 0 (x 0) < 40 := checkedEncoding.digit 0 _
  have hb : code 1 (x 1) < 40 := checkedEncoding.digit 1 _
  have hc : code 2 (x 2) < 40 := checkedEncoding.digit 2 _
  have hd : code 3 (x 3) < 40 := checkedEncoding.digit 3 _
  have he : code 4 (x 4) < 20 := checkedEncoding.digit 4 _
  have hf : code 5 (x 5) < 6 := checkedEncoding.digit 5 _
  unfold key size
  omega

private theorem jump_eq (k : ℕ) (i : Color) (b : Bool) :
    let t := k / weight i.val
    let x := t % radix i.val
    let y := (t / radix i.val) % radix (i.val+1)
    jump table k i b = k - weight i.val * x +
      weight i.val * changeRow i.val x y (if b then -1 else 1) := by
  intro t x y
  let j := t % (radix i.val * radix (i.val+1))
  have hr : 0 < radix i.val * radix (i.val+1) :=
    (by decide : ∀ i : Color, 0 < radix i.val * radix (i.val+1)) i
  have hj : j < 1600 := (Nat.mod_lt _ hr).trans_le
    ((by decide : ∀ i : Color, radix i.val * radix (i.val+1) ≤ 1600) i)
  have hx : j % radix i.val = x := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hy : j / radix i.val = y := by
    unfold j y
    exact Nat.mod_mul_right_div_self _ _ _
  cases b <;> simp only [jump, Bool.false_eq_true, ↓reduceIte, table,
    Vector.getElem_ofFn] <;> rw [Nat.mod_eq_of_lt hj, hx, hy]

private theorem place (x : Rows) (i : Color) :
    let t := key x / weight i.val
    t % radix i.val = code i.val (x i.castSucc) ∧
      (t / radix i.val) % radix (i.val+1) = code (i.val+1) (x i.succ) := by
  have ha : code 0 (x 0) < 40 := checkedEncoding.digit 0 _
  have hb : code 1 (x 1) < 40 := checkedEncoding.digit 1 _
  have hc : code 2 (x 2) < 40 := checkedEncoding.digit 2 _
  have hd : code 3 (x 3) < 40 := checkedEncoding.digit 3 _
  have he : code 4 (x 4) < 20 := checkedEncoding.digit 4 _
  have hf : code 5 (x 5) < 6 := checkedEncoding.digit 5 _
  have hg : code 6 (x 6) < 1 := checkedEncoding.digit 6 _
  fin_cases i
  · change key x / 1 % 40 = code 0 (x 0) ∧
        key x / 1 / 40 % 40 = code 1 (x 1)
    unfold key
    omega
  · change key x / 40 % 40 = code 1 (x 1) ∧
        key x / 40 / 40 % 40 = code 2 (x 2)
    unfold key
    omega
  · change key x / 1600 % 40 = code 2 (x 2) ∧
        key x / 1600 / 40 % 40 = code 3 (x 3)
    unfold key
    omega
  · change key x / 64000 % 40 = code 3 (x 3) ∧
        key x / 64000 / 40 % 20 = code 4 (x 4)
    unfold key
    omega
  · change key x / 2560000 % 20 = code 4 (x 4) ∧
        key x / 2560000 / 20 % 6 = code 5 (x 5)
    unfold key
    omega
  · change key x / 51200000 % 6 = code 5 (x 5) ∧
        key x / 51200000 / 6 % 1 = code 6 (x 6)
    unfold key
    omega

private theorem credit (x : Rows) :
    key x = ∑ i : Color, weight i.val * code i.val (x i.castSucc) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change key x = 1 * code 0 (x 0) + (40 * code 1 (x 1) + (1600 * code 2 (x 2) +
    (64000 * code 3 (x 3) + (2560000 * code 4 (x 4) + 51200000 * code 5 (x 5)))))
  simp [key, add_assoc]

private theorem neighbor (x y : Rows) (i : Color)
    (he : ∀ j, j ≠ i.castSucc → y j = x j) (b : Bool)
    (hm : code i.val (y i.castSucc) =
      changeRow i.val (code i.val (x i.castSucc)) (code (i.val+1) (x i.succ))
        (if b then -1 else 1)) :
    key y = jump table (key x) i b := by
  obtain ⟨hx,hy⟩ := place x i
  rw [jump_eq, hx, hy, ← hm, credit, credit]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (f := fun j : Color => weight j.val * code j.val (x j.castSucc))
      _ (Finset.mem_univ i), Nat.add_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [he _ (by simpa using (Finset.mem_erase.mp hj).1 : j.castSucc ≠ i.castSucc)]

private theorem valid_at {a : ByteArray} {n : ℕ} (h : valid table a n = true) :
    dist a 0 = 0 ∧ ∀ k < n, validAt table a k = true := by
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

private theorem edge {a : ByteArray} (ha : valid table a size = true) (x : Rows)
    (i : Color) (b : Bool) : dist a (key x) ≤ dist a (jump table (key x) i b) + 1 := by
  have ht := (valid_at ha).2 _ (key_lt x)
  simp only [validAt, Bool.and_eq_true] at ht
  have h : safe table a (key x) i = true := by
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

def pack (g : G) : Entries :=
  ⟨matrix g 0 1, matrix g 0 2, matrix g 0 3, matrix g 0 4, matrix g 0 5,
   matrix g 0 6, matrix g 1 2, matrix g 1 3, matrix g 1 4, matrix g 1 5,
   matrix g 1 6, matrix g 2 3, matrix g 2 4, matrix g 2 5, matrix g 2 6,
   matrix g 3 4, matrix g 3 5, matrix g 3 6, matrix g 4 5, matrix g 4 6,
   matrix g 5 6⟩

theorem pack_one : pack 1 = zero := by rfl

def residue (t : ℤˣ) : R := ((t : ℤ) : ZMod 6)

theorem unit_sign (t : ℤˣ) : residue t = 1 ∨ residue t = -1 := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> decide

set_option maxHeartbeats 1500000 in
theorem left_pack (g : G) (i : Color) (t : ℤˣ) :
    left (pack g) (residue t) i = pack (X i (t : ℤ) * g) := by
  fin_cases i <;> simp only [pack, row_update] <;>
    simp +decide [matrix_diagonal, residue, left] <;> rfl

set_option maxHeartbeats 1500000 in
theorem right_pack (g : G) (i : Color) (t : ℤˣ) :
    right (pack g) (residue t) i = pack (g * X i (t : ℤ)) := by
  have move (r j : Fin 7) : matrix (g * X i (t : ℤ)) r j =
      matrix g r j + if j = i.succ then ((t : ℤ) : ZMod 6) * matrix g r i.castSucc else 0 := by
    split
    · subst j
      exact col g i (t : ℤ) r
    · rw [add_zero]
      exact other g i (t : ℤ) r j (by assumption)
  fin_cases i <;> simp only [pack, move] <;>
    simp +decide [matrix_diagonal, residue, right] <;> rfl

private theorem shaped (b : Entries) (i : Fin 7) : shape i.val (row b i) := by
  constructor
  · intro h
    obtain rfl : i = 4 := Fin.ext h
    rfl
  constructor
  · intro h
    obtain rfl : i = 5 := Fin.ext h
    exact ⟨rfl,rfl⟩
  · intro h
    obtain rfl : i = 6 := Fin.ext h
    rfl

private theorem payment {a : ByteArray} (ha : valid table a size = true)
    (g : G) (i : Color) (t : ℤˣ) :
    dist a (key (row (pack g))) ≤ dist a (key (row (pack (X i (t : ℤ) * g)))) + 1 := by
  rw [← left_pack]
  have he (j : Fin 7) (h : j ≠ i.castSucc) :
      row (left (pack g) (residue t) i) j = row (pack g) j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  have hp (x y : R) : parity (x + residue t * y) = parity x + parity y :=
    (by decide : ∀ s x y : R, s = 1 ∨ s = -1 → parity (x+s*y) = parity x + parity y)
      _ _ _ (unit_sign t)
  have h1 (x : R) : parity (x + residue t) = parity x + 1 := by
    simpa [show parity 1 = 1 by rfl] using hp x 1
  have hm : row (left (pack g) (residue t) i) i.castSucc =
      add (row (pack g) i.castSucc) (row (pack g) i.succ) (residue t) := by
    fin_cases i <;> simp [row, left, add, hp, h1, Fin.castSucc, Fin.succ]
  obtain ⟨b,hb⟩ := checkedEncoding.step i _ _ _ (shaped (pack g) i.castSucc)
    (shaped (pack g) i.succ) (unit_sign t)
  rw [neighbor _ _ i he b (by rw [hm]; exact hb)]
  exact edge ha _ _ _

theorem projection_lower {a : ByteArray} (ha : valid table a size = true) (g : G) :
    dist a (key (row (pack g))) ≤ wordLength g := by
  obtain ⟨w, rfl, hw⟩ := shortest_word g
  rw [← hw]
  clear hw
  induction w with
  | nil => exact (valid_at ha).1.le
  | cons l w ih =>
    obtain ⟨i,t⟩ := l
    have h := payment ha (X i (t : ℤ) * Word.eval w 6) i (-t)
    rw [Units.val_neg] at h
    simp only [X, zpow_neg, inv_mul_cancel_left] at h
    exact le_trans h (Nat.succ_le_succ ih)

theorem reverse_lower {a : ByteArray} (ha : valid table a size = true) (g : G) :
    dist a (key (row (reflect (pack g)))) ≤ wordLength g := by
  obtain ⟨w, hw, _⟩ := shortest_word g
  let y := (reflectedWord w).eval 6
  have he : matrix y = Exact.reflect (matrix g) := by rw [← hw]; exact reflect_eval _
  have hx : reflect (pack g) = pack y := by
    simp only [pack, he]
    rfl
  rw [hx, ← length_reflect he]
  exact projection_lower ha _

end UnitriangularModularDiameter.Exact.MixedColumns
