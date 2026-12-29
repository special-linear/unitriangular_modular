module

public import ExactDiameters.Binary.WindowBits
public import ExactDiameters.Common.Columns
public import ExactDiameters.Common.Orbits

/-! # The packed operations on binary matrices of sizes nine and ten -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev G := Unitriangular 9 2
abbrev H := Unitriangular 8 2

def val (b : Bool) : ZMod 2 := if b then 1 else 0

theorem val_xor (u v : Bool) : val (u ^^ v) = val u + val v := by
  cases u <;> cases v <;> decide

theorem val_and (u v : Bool) : val (u && v) = val u * val v := by
  cases u <;> cases v <;> decide

noncomputable def decode (b : Key) : G :=
  ofUpper fun i j => val (entry b i.val j.val)

/-- The leading block read without a tenth column. -/
noncomputable def small (x : W) : H :=
  ofUpper fun i j => val (entry (embed x) i.val j.val)

noncomputable def len (b : Key) : ℕ := wordLength (decode b)
noncomputable def size9 (x : W) : ℕ := wordLength (small x)

theorem big_entry (b : Key) {i j : Fin 10} (h : i < j) :
    matrix (decode b) i j = val (entry b i.val j.val) := ofUpper_entry _ h

theorem small_entry (x : W) {i j : Fin 9} (h : i < j) :
    matrix (small x) i j = val (entry (embed x) i.val j.val) := ofUpper_entry _ h

theorem full_entry (b : Key) (i j : Fin 10) :
    matrix (decode b) i j = val (upper b i.val j.val) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [big_entry b h, upper, ite_eq_left (show i.val < j.val from h)]
  · simp [matrix_diagonal, upper, val]
  · have h' : j.val < i.val := h
    simp [matrix_of_lt _ h, upper, not_lt_of_gt h', h'.ne.symm, val]

private theorem rev_val {n : ℕ} (i : Fin (n+1)) : i.rev.val = n - i.val := by
  rw [Fin.val_rev]
  omega

theorem decode_mirror (b : Key) : matrix (decode (mirror b)) = reflect (matrix (decode b)) := by
  ext i j
  change _ = matrix (decode b) j.rev i.rev
  rcases lt_trichotomy i j with h | rfl | h
  · rw [big_entry _ h, big_entry _ (by simpa : j.rev < i.rev), (mirrorBits b).apply i j h,
      rev_val, rev_val]
  · rw [matrix_diagonal, matrix_diagonal]
  · rw [matrix_of_lt _ h, matrix_of_lt _ (by simpa)]

theorem small_flip (x : W) : matrix (small (flip x)) = reflect (matrix (small x)) := by
  ext i j
  change _ = matrix (small x) j.rev i.rev
  rcases lt_trichotomy i j with h | rfl | h
  · rw [small_entry _ h, small_entry _ (by simpa : j.rev < i.rev), rev_val, rev_val]
    exact congrArg val ((flipBits x).apply i.castSucc j.castSucc (by simpa) j.isLt)
  · rw [matrix_diagonal, matrix_diagonal]
  · rw [matrix_of_lt _ h, matrix_of_lt _ (by simpa)]

theorem decode_inverse (b : Key) : decode (inverse b) = (decode b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply ext_upper
  intro i j h
  change (matrix (decode (inverse b)) * matrix (decode b)) i j = (1 : SquareMatrix 9 2) i j
  rw [Matrix.one_apply_ne h.ne, Matrix.mul_apply]
  have hv := congrArg val ((invBits b).apply i j h)
  simp only [dot, val_xor, val_and] at hv
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    full_entry, ← add_assoc]
  exact hv

theorem small_inverse (x : W) : small (inverse9 x) = (small x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply ext_upper
  intro i j h
  change (matrix (small (inverse9 x)) * matrix (small x)) i j = (1 : SquareMatrix 8 2) i j
  rw [Matrix.one_apply_ne h.ne, Matrix.mul_apply]
  have hv : matrix (decode (inverse (embed x)) * decode (embed x)) i.castSucc j.castSucc = 0 := by
    rw [decode_inverse, inv_mul_cancel]
    exact Matrix.one_apply_ne (by simpa using h.ne)
  change (matrix (decode (inverse (embed x))) * matrix (decode (embed x))) _ _ = 0 at hv
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, matrix_of_lt _ (Fin.castSucc_lt_last j),
    mul_zero, add_zero] at hv
  rw [← hv]
  have sub (b : Key) (r c : Fin 9) :
      matrix (decode b) r.castSucc c.castSucc = matrix (small b.x) r c := by
    rcases lt_trichotomy r c with hl | rfl | hl
    · rw [big_entry _ (by simpa : r.castSucc < c.castSucc), small_entry _ hl]
      simp only [entry, Fin.val_castSucc, beq_eq_false_iff_ne.mpr c.isLt.ne, Bool.false_eq_true,
        ite_false, embed]
    · rw [matrix_diagonal, matrix_diagonal]
    · rw [matrix_of_lt _ hl, matrix_of_lt _ (by simpa)]
  simp only [sub]
  rfl

theorem small_move (x : W) (i : Fin 8) : small (move9 i.val x) = X i 1 * small x := by
  have sm (r c : Fin 9) :
      matrix (small x) r c = val (upper (embed x) r.val c.val) := by
    rcases lt_trichotomy r c with h | rfl | h
    · rw [small_entry x h, upper, ite_eq_left (show r.val < c.val from h)]
    · simp [matrix_diagonal, upper, val]
    · have h' : c.val < r.val := h
      simp [matrix_of_lt _ h, upper, not_lt_of_gt h', h'.ne.symm, val]
  apply ext_upper
  intro r c h
  have hs := (stepBits (embed x) i.castSucc).apply r.castSucc c.castSucc (by simpa)
  have he : move (embed x) i.castSucc = embed (move9 i.val x) := by
    have hc : ∀ j : Fin 8, moveCol j.val 0 = 0 := by decide
    simp [move, embed, hc]
  rw [he, Fin.val_castSucc, Fin.val_castSucc, Fin.val_castSucc] at hs
  rw [small_entry _ h, hs, row_update, small_entry _ h, sm i.succ]
  by_cases hr : r = i.castSucc
  · subst r
    simp [val_xor]
  · have hn : r.val ≠ i.val := fun he => hr (Fin.ext he)
    simp [hn, hr]

theorem decode_move (b : Key) (i : Fin 9) : decode (move b i) = X i 1 * decode b := by
  apply ext_upper
  intro r c h
  rw [big_entry _ h, (stepBits b i).apply r c h, row_update, big_entry _ h,
    full_entry b i.succ]
  by_cases hr : r = i.castSucc
  · subst r
    simp [val_xor]
  · have hn : r.val ≠ i.val := fun he => hr (Fin.ext he)
    simp [hn, hr]

@[simp] theorem len_mirror (b : Key) : len (mirror b) = len b := length_reflect (decode_mirror b)

@[simp] theorem len_inverse (b : Key) : len (inverse b) = len b := by
  rw [len, decode_inverse, length_inv]; rfl

@[simp] theorem size9_flip (x : W) : size9 (flip x) = size9 x := length_reflect (small_flip x)

@[simp] theorem size9_inverse (x : W) : size9 (inverse9 x) = size9 x := by
  rw [size9, small_inverse, length_inv]; rfl

end UnitriangularModularDiameter.Exact.DoubleSweep
