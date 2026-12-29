module

public import ExactDiameters.Six.Chart.FoldedChart
import Mathlib.Tactic.FinCases

/-! # Signed representatives in the size-five chart -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

variable {q : ℕ} {c : Chart}

theorem signed_representative (h : chartOK q c = true) (b : E q) (hb : col b = 0) :
    let a := address c (block b)
    let j := rank c a.mask (row b)
    a.id < c.reps.size ∧ j < c.rows.size ∧
    ∃ s < 16, flip s b = join q c.reps[a.id]! c.rows[j]! := by
  let a := address c (block b)
  let j := rank c a.mask (row b)
  rw [chartOK, Bool.and_eq_true] at h
  have hp := every_spec h.1 _ (block_lt b)
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  have hs : a.mask < 8 := hp.1.2
  have hr := every_spec (every_spec h.2 _ hs) _ (row_lt b)
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  refine ⟨hp.1.1,hr.1,?_⟩
  have eq (s : ℕ) (hs : s < 16)
      (hm : block (flip s b) = orientBlock q (block b) a.mask)
      (he : row (flip s (join q 0 (row b))) = c.rows[j]!) :
      ∃ i < 16, flip i b = join q c.reps[a.id]! c.rows[j]! := by
    have hr' : row (flip s b) = c.rows[j]! := by
      simpa only [row,flip,join,head_push,drop_push] using he
    have hm' : block (flip s b) = c.reps[a.id]! := hm.trans hp.2
    exact ⟨s,hs,by rw [← hm', ← hr', join_eta (flip_zero s hb)]⟩
  rcases hr.2 with he|he
  · apply eq (2*a.mask) (by omega) _ he
    simp only [orientBlock, block, join, flip, head_push, drop_push]
  · apply eq (2*a.mask+1) (by omega) _ he
    have e : ∀ s : Fin 8, block (flip (2*s.val+1) b) = block (flip (2*s.val) b) := by
      intro s; fin_cases s <;> rfl
    rw [show block (flip (2*a.mask+1) b) = _ from e ⟨_,hs⟩]
    simp only [orientBlock, block, join, flip, head_push, drop_push]

end UnitriangularModularDiameter.Exact.FoldedSix
