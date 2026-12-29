module

public import ExactDiameters.Six.Chart.FoldedChart
import Mathlib.Tactic.FinCases

/-! # Certifying upper estimates on a chart with redundant representatives

We check descent for every stored pair. At a descent step the next
matrix need not be the representative used for the next lookup.
It suffices that normalization preserves its length. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

variable {q cap : ℕ} {a : ByteArray} {c : Chart}

private theorem desc_step (b : E q) (hz : col b = 0) (i : Color) (hi : i.val < 4) (d : ℕ)
    (h : down c a b d i = true) :
    ∃ y : E q, col y = col b ∧ estimate c a y < d ∧ len b ≤ len y + 1 := by
  have stable (n : Bool) : col (move b (i,n)) = col b := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col hz
    fin_cases i <;> first | exact ((by decide : ¬ _) hi).elim |
      simp [col, move, left, h0, h1, h2, h3, h4]
  simp only [down, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hp|hn
  · refine ⟨move b (i,false),?_,hp,(model q).move_back b _⟩
    exact stable _
  · refine ⟨move b (i,true),?_,hn,(model q).move_back b _⟩
    exact stable _


private theorem label_step (ha : valid q c a cap = true) (b : E q) (hb : col b = 0) :
    estimate c a b ≤ cap ∧ (len b = 0 ∨
      ∃ y : E q, col y = 0 ∧ estimate c a y < estimate c a b ∧ len b ≤ len y + 1) := by
  rw [valid, Bool.and_eq_true] at ha
  let addr := address c (block b)
  let i := addr.id
  let j := rank c addr.mask (row b)
  let x := join q c.reps[i]! c.rows[j]!
  have hx : col x = 0 := col_join _ _ _
  obtain ⟨hi,hj,he⟩ := reduce_chart ha.1 b hb
  have hd := every_spec (parallel_spec ha.2 i (Nat.zero_le _) (by simpa using hi)) j hj
  simp only [descends, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  refine ⟨hd.1,?_⟩
  change len x = len b at he
  rw [← he]
  rcases hd.2 with (((hz|h1)|h2)|h3)|h4
  · have hh := join_eta hx
    change block x = 0 ∧ row x = 0 at hz
    rw [hz.1,hz.2] at hh
    have e : x = zero := by
      rw [← hh]
      simp [join,zero,head,dropDigit]
    left
    rw [e,len,decode_zero]
    simpa only [ColumnLift.Encoding.len, ColumnLift.Encoding.restore] using (model q).len_one
  all_goals
    right
    simp only [← hx]
  · exact desc_step x hx 0 (by decide) _ h1
  · exact desc_step x hx 1 (by decide) _ h2
  · exact desc_step x hx 2 (by decide) _ h3
  · exact desc_step x hx 3 (by decide) _ h4

theorem estimate_le (ha : valid q c a cap = true) (b : E q) (hb : col b = 0) :
    estimate c a b ≤ cap := (label_step ha b hb).1

theorem subgroup_bound (ha : valid q c a cap = true) (b : E q) (hb : col b = 0) :
    len b ≤ estimate c a b := by
  induction h : estimate c a b using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rcases (label_step ha b hb).2 with hz|⟨y,hy,hl,ht⟩
    · omega
    have := ih (estimate c a y) (by omega) y hy rfl
    omega

end UnitriangularModularDiameter.Exact.FoldedSix
