module

public import SixCuts
public import ExactDiameters.Six.Scans.DirectWord

/-! # Bounds from the additional six-row paths -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Deep

set_option autoImplicit false

open Direct

variable {q cap budget rad n : ℕ} {a : ByteArray} {c : Chart} {ps : Plans q}
    {xs : Cuts q} {g : E q}

theorem compiled {u : Cut q} {v : ℕ} {ws : List Path} (h : u ∈ compile q v ws) :
    len u.clear ≤ u.cost ∧ col (mul u.clear (column q v)) = 0 := by
  induction ws using List.reverseRecOn with
  | nil => simp [compile] at h
  | append_singleton ws w ih =>
    rw [compile,List.foldl_append,List.foldl_cons,List.foldl_nil] at h
    dsimp only at h
    split at h
    · rename_i h0
      rw [put] at h
      split at h
      · exact ih h
      rcases List.mem_cons.mp h with he|h
      · subst u; exact ⟨run_le _ _,eq_of_beq h0⟩
      exact ih h
    · exact ih h

theorem clear_sound (ha : valid q c a cap = true) (hc : xs = cuts ps rad n)
    (h : clear xs c a budget g = true) : len g ≤ budget := by
  rw [clear,hc,cuts,atN_ofFn _ (col_lt g)] at h
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp h
  obtain ⟨hd,hz⟩ := compiled hu
  have hz' : col (mul u.clear g) = 0 := by
    simpa only [column,col,head_push,drop_push,mul] using hz
  have hl := subgroup_bound ha _ hz'
  have hu' : len g ≤ len u.clear + len (mul u.clear g) := (model q).undo_le _ _
  rw [price_eq,decide_eq_true_eq] at he
  omega

theorem roll_back (g : E q) (i : Step) : len g ≤ len (roll g i) + 1 := by
  rw [roll,len_mirror,← len_mirror g]
  exact (model q).move_back _ _

theorem shift_sound (ha : valid q c a cap = true) (hc : xs = cuts ps rad n)
    (h : shift xs c a budget g = true) : len g ≤ budget := by
  rw [shift,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  rcases h with h|⟨hb,h|h⟩
  · exact clear_sound ha hc h
  · exact (roll_back g (0,false)).trans ((Nat.add_le_add_right (clear_sound ha hc h) 1).trans
      (by omega))
  · exact (roll_back g (0,true)).trans ((Nat.add_le_add_right (clear_sound ha hc h) 1).trans
      (by omega))

theorem extra_sound (ha : valid q c a cap = true) (hc : xs = cuts ps rad n)
    (h : extra xs c a budget g = true) : len g ≤ budget := by
  rw [extra,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨hb,h⟩
  · exact shift_sound ha hc h
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  have aux (j : Step) (hh : clear xs c a (budget-2) (roll (roll g i) j) = true) :
      len g ≤ budget := by
    have := clear_sound ha hc hh
    have := roll_back (roll g i) j
    have := roll_back g i
    omega
  exact (Bool.or_eq_true _ _ |>.mp hi).elim (aux _) (aux _)

theorem sweep_sound (ha : valid q c a cap = true) (hc : xs = cuts ps rad n)
    (h : sweep xs c a budget g = true) : len g ≤ budget := by
  simp only [sweep,Bool.or_eq_true] at h
  rcases h with (h|h)|(h|h) <;>
    simpa only [len_inv,len_mirror] using extra_sound ha hc h

end UnitriangularModularDiameter.Exact.FoldedSix.Deep
