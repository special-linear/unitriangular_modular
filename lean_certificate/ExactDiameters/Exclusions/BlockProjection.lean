module

public import ExactDiameters.Exclusions.BlockIndex
import Mathlib.Tactic.FinCases

/-! # The projected distance is a lower bound for signed word length -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BlockColumns

open FixedModulus FixedModulus.Binary

set_option autoImplicit false

abbrev G := Unitriangular 7 4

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

private theorem edge {a : ByteArray} (ha : valid a size = true) (x : Entries)
    (i : Color) (b : Bool) : dist a (key x) ≤ dist a (jump (key x) i b) + 1 := by
  have ht := (valid_at ha).2 _ (key_lt x)
  simp only [validAt, Bool.and_eq_true] at ht
  have h : safe a (key x) i = true := by
    obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := ht
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at h
  cases b
  · exact h.1
  exact h.2

def pack (g : G) : Entries :=
  ⟨matrix g 0 1, matrix g 0 2, matrix g 0 3, matrix g 0 4, matrix g 0 5,
   matrix g 0 6, matrix g 0 7, matrix g 1 2, matrix g 1 3, matrix g 1 4,
   matrix g 1 5, matrix g 1 6, matrix g 1 7, matrix g 2 3, matrix g 2 4,
   matrix g 2 5, matrix g 2 6, matrix g 2 7, matrix g 3 4, matrix g 3 5,
   matrix g 3 6, matrix g 3 7, matrix g 4 5, matrix g 4 6, matrix g 4 7,
   matrix g 5 6, matrix g 5 7, matrix g 6 7⟩

theorem pack_one : pack 1 = zero := by rfl

def residue (t : ℤˣ) : R := ((t : ℤ) : ZMod 4)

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
  have move (r j : Fin 8) : matrix (g * X i (t : ℤ)) r j =
      matrix g r j + if j = i.succ then ((t : ℤ) : ZMod 4) * matrix g r i.castSucc else 0 := by
    split
    · subst j
      exact col g i (t : ℤ) r
    · rw [add_zero]
      exact other g i (t : ℤ) r j (by assumption)
  fin_cases i <;> simp only [pack, move] <;>
    simp +decide [matrix_diagonal, residue, right] <;> rfl

private theorem payment {a : ByteArray} (ha : valid a size = true)
    (g : G) (i : Color) (t : ℤˣ) :
    dist a (key (pack g)) ≤ dist a (key (pack (X i (t : ℤ) * g))) + 1 := by
  rw [← left_pack]
  obtain ⟨n,hn⟩ := neighbor (pack g) (residue t) (unit_sign t) i
  rw [hn]
  exact edge ha _ _ _

theorem projection_lower {a : ByteArray} (ha : valid a size = true) (g : G) :
    dist a (key (pack g)) ≤ wordLength g := by
  obtain ⟨w, rfl, hw⟩ := shortest_word g
  rw [← hw]
  clear hw
  induction w with
  | nil => exact (valid_at ha).1.le
  | cons l w ih =>
    obtain ⟨i,t⟩ := l
    have h := payment ha (X i (t : ℤ) * Word.eval w 4) i (-t)
    rw [Units.val_neg] at h
    simp only [X, zpow_neg, inv_mul_cancel_left] at h
    exact le_trans h (Nat.succ_le_succ ih)

theorem reverse_lower {a : ByteArray} (ha : valid a size = true) (g : G) :
    dist a (key (reflect (pack g))) ≤ wordLength g := by
  obtain ⟨w, hw, _⟩ := shortest_word g
  let y := (reflectedWord w).eval 4
  have he : matrix y = Exact.reflect (matrix g) := by rw [← hw]; exact reflect_eval _
  have hx : reflect (pack g) = pack y := by
    simp only [pack, he]
    rfl
  rw [hx, ← length_reflect he]
  exact projection_lower ha _

end UnitriangularModularDiameter.Exact.BlockColumns
