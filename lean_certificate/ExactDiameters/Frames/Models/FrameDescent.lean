module

public import ExactDiameters.Frames.Models.FrameChart

/-! # Upper estimates from strictly descending labels -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q cap : ℕ} {E : Type} {o : Ops k q E} {c : Chart} {a : ByteArray}

namespace Model

variable (M : Model o)

private theorem label_step (ha : valid o c a cap = true) (b : E) (hb : o.col b = 0) :
    estimate o c a b ≤ cap ∧ (M.len b = 0 ∨
      ∃ y : E, o.col y = 0 ∧ estimate o c a y < estimate o c a b ∧ M.len b ≤ M.len y + 1) := by
  rw [valid, Bool.and_eq_true] at ha
  let addr := address c (o.block b)
  let i := addr.id
  let j := rank c addr.mask (o.row b)
  let h := c.reps[i]!
  let x := o.join h c.rows[j]!
  obtain ⟨hi,hj,hr,he⟩ := M.reduce_chart ha.1 b hb
  have hp := Slices.spec ha.2 i (Nat.zero_le _) (by simpa using hi)
  simp only [Bool.and_eq_true,beq_iff_eq] at hp
  have hd := all_spec hp.2 j hj
  simp only [descends, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  refine ⟨hd.1,?_⟩
  change M.len x = M.len b at he
  rw [← he]
  have next (t : Step k) (ht : t.1.val < k)
      (hs : estimate o c a (o.move x t) < estimate o c a b) :
      ∃ y : E, o.col y = 0 ∧ estimate o c a y < estimate o c a b ∧ M.len x ≤ M.len y + 1 :=
    ⟨o.move x t,M.step_zero _ _ _ ht _,hs,M.enc.move_back x t⟩
  rcases hd.2 with ((hz|h1)|h2)|hm
  · left
    have hu : x = M.pack 1 := by
      change h = 0 ∧ c.rows[j]! = 0 at hz
      unfold x
      rw [hz.1,hz.2,M.join_zero,M.pack_one]
    rw [hu]
    exact M.enc.len_one
  · right
    apply next (0,false) M.positive
    exact (M.first_index (a := a) (h := h) hj hp.1.1 hp.1.2 false).trans_lt h1
  · right
    apply next (0,true) M.positive
    exact (M.first_index (a := a) (h := h) hj hp.1.1 hp.1.2 true).trans_lt h2
  · right
    obtain ⟨edge,hedge,hs⟩ := List.any_eq_true.mp hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hedge
    have ht' : 0 < t.1.val ∧ t.1.val < k := of_decide_eq_true (List.mem_filter.mp ht).2
    apply next t ht'.2
    exact (M.middle_index (a := a) (h := h) ha.1 hj hr t ht'.1).trans_lt (of_decide_eq_true hs)

include M in
theorem estimate_le (ha : valid o c a cap = true) (b : E) (hb : o.col b = 0) :
    estimate o c a b ≤ cap := (M.label_step ha b hb).1

theorem subgroup_bound (ha : valid o c a cap = true) (b : E) (hb : o.col b = 0) :
    M.len b ≤ estimate o c a b := by
  induction h : estimate o c a b using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rcases (M.label_step ha b hb).2 with hz|⟨y,hy,hl,ht⟩
    · omega
    have := ih (estimate o c a y) (by omega) y hy rfl
    omega

end Model

end UnitriangularModularDiameter.Exact.Frames
