module

public import ExactDiameters.Products

/-! # Vanishing of a pair of adjacent entries interchanged by reflection -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

variable {d m k : ℕ} {g h : Unitriangular d m}

theorem first_inv_zero (i : Fin d) (he : firstSuperdiagonal g⁻¹ i = 0) :
    firstSuperdiagonal g i = 0 := by
  have hh := firstSuperdiagonal_mul g g⁻¹ i
  rw [mul_inv_cancel, he, add_zero] at hh
  rw [← hh]
  exact Matrix.one_apply_ne (by simp [Fin.ext_iff])

theorem first_reflect (i : Fin d) (he : matrix h = reflect (matrix g)) :
    firstSuperdiagonal h i.rev = firstSuperdiagonal g i := by
  unfold firstSuperdiagonal
  rw [he, ← Fin.rev_succ, ← Fin.rev_castSucc]
  simp [reflect]

theorem Represents.zero_entry (hr : Represents g h) (i : Fin d)
    (hi : firstSuperdiagonal h i = 0) (hj : firstSuperdiagonal h i.rev = 0) :
    firstSuperdiagonal g i = 0 := by
  obtain ⟨y, s, ho, he⟩ := hr
  have hy : matrix y = signDiagonal m s * matrix h * signDiagonal m s := by
    rw [he, ← mul_assoc, ← mul_assoc, signDiagonal_mul_self, one_mul, mul_assoc,
      signDiagonal_mul_self, mul_one]
  have zero (c : Fin d) (hc : firstSuperdiagonal h c = 0) : firstSuperdiagonal y c = 0 := by
    let r : Root d := ⟨(c.castSucc,c.succ), by simp [Fin.lt_def]⟩
    change matrix y r.row r.col = 0
    rw [hy, signDiagonal_entry]
    exact mul_eq_zero_of_right _ hc
  rcases ho with h | h | h | h
  · exact h ▸ zero i hi
  · exact first_inv_zero i (h ▸ zero i hi)
  · exact (first_reflect i h).symm.trans (zero _ hj)
  · exact first_inv_zero i ((first_reflect i h).symm.trans (zero _ hj))

def zeroPair (m : ℕ) (i : Fin d) (a : ℕ) : Bool :=
  decide (Products.digit m a i.castSucc i.succ = 0 ∧
    Products.digit m a i.rev.castSucc i.rev.succ = 0)

/-- At the target level itself, a common zero in both reflected positions
on the entire list suffices for the two-neighbor argument. -/
theorem diameter_le_of_zero_pair {keys : List ℕ} (hm : 2 < m) (i : Fin d)
    (cover : Covers d m k keys) (hz : keys.all (zeroPair m i) = true) :
    diameter d m ≤ (k : ℕ∞) := by
  apply diameter_le_of_zero_entry hm i
  intro g hg
  obtain ⟨a, ha, hr⟩ := cover g hg
  have h := List.all_eq_true.mp hz a ha
  have hd (c : Fin d) : firstSuperdiagonal (ofKey d m a) c =
      Products.digit m a c.castSucc c.succ := by
    rw [firstSuperdiagonal, ofKey, ofUpper_entry _ (by simp [Fin.lt_def]), Nat.choose_two_right]
    rfl
  apply hr.zero_entry
  · rw [hd]; exact (of_decide_eq_true h).1
  · rw [hd]; exact (of_decide_eq_true h).2

end UnitriangularModularDiameter.Exact
