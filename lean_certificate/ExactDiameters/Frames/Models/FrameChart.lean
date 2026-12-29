module

public import ExactDiameters.Frames.Models.FrameModel

/-! # Moving between concrete matrices and stored slots -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q cap : ℕ} {E : Type} {o : Ops k q E} {c : Chart} {a : ByteArray}

namespace Model

variable (M : Model o)

theorem reduce_chart (h : chartOK o c = true) (b : E) (hb : o.col b = 0) :
    let a := address c (o.block b)
    let j := rank c a.mask (o.row b)
    a.id < c.reps.size ∧ j < c.rows.size ∧
    (∃ x, c.rows[j]! = o.row x) ∧ M.len (o.join c.reps[a.id]! c.rows[j]!) = M.len b := by
  let a := address c (o.block b)
  let j := rank c a.mask (o.row b)
  rw [chartOK, Bool.and_eq_true] at h
  have hp := Slices.spec h.1 (o.block b) (Nat.zero_le _) (by simpa using M.block_lt b)
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  have hs : a.mask < innerSigns k := hp.1.2
  have hr := all_spec (all_spec h.2 _ hs) _ (M.row_lt b)
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  refine ⟨hp.1.1,hr.1,?_⟩
  have eq (s : ℕ) (hs : s < signs k)
      (hm : o.block (o.flip s b) = orientBlock o (o.block b) a.mask)
      (he : o.row (o.flip s (o.join 0 (o.row b))) = c.rows[j]!) :
      (∃ x, c.rows[j]! = o.row x) ∧ M.len (o.join c.reps[a.id]! c.rows[j]!) = M.len b := by
    rw [M.flip_row] at he
    have hm' : o.block (o.flip s b) = c.reps[a.id]! := hm.trans hp.2
    refine ⟨⟨_,he.symm⟩,?_⟩
    rw [← hm', ← he, M.join_eta (M.flip_zero s hb), M.len_flip _ hs]
  have hu := M.sign_bound _ hs
  rcases hr.2 with he|he
  · exact eq (2*a.mask) (by omega) (M.flip_block _ hs b).1 he
  · exact eq (2*a.mask+1) hu (M.flip_block _ hs b).2 he

include M

theorem first_index {i j h : ℕ} (hj : j < c.rows.size)
    (hi : (address c (o.block (o.join h 0))).id = i)
    (hs : (address c (o.block (o.join h 0))).mask = 0) (n : Bool) :
    let e := route o c (turns o c) (shifts c k) h
    let y := o.move (o.join h c.rows[j]!) (0,n)
    estimate o c a y = dist a (i*c.rows.size + atV (if n then e.minus else e.plus) j) := by
  dsimp only [estimate,index,atRow,route,turns]
  rw [M.first_block,hi,hs,M.first_row,atV_ofFn _ (M.top_lt _)]
  cases n <;> simp only [Bool.false_eq_true, ite_false, ite_true, atV_ofFn _ hj]

theorem middle_index {j h : ℕ} (ha : chartOK o c = true) (hj : j < c.rows.size)
    (hr : ∃ x, c.rows[j]! = o.row x) (t : Step k) (ht : 0 < t.1.val) :
    let adr := address c (o.block (o.move (o.join h 0) t))
    let y := o.move (o.join h c.rows[j]!) t
    estimate o c a y = dist a (adr.id*c.rows.size + atV (atV (shifts c k) adr.mask) j) := by
  let b := o.move (o.join h 0) t
  have hp := Slices.spec (Bool.and_eq_true_iff.mp ha).1 (o.block b) (Nat.zero_le _)
    (by simpa using M.block_lt b)
  have hs : (address c (o.block b)).mask < innerSigns k := by
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.2
  dsimp only [estimate,index,atRow,shifts]
  rw [M.step_block _ _ _ ht, atV_ofFn _ hs, atV_ofFn _ hj]
  obtain ⟨x,hx⟩ := hr
  dsimp only
  rw [hx,M.step_row _ _ _ ht]

end Model

end UnitriangularModularDiameter.Exact.Frames
