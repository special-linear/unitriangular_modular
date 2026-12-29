module

public import ExactDiameters.Frames.Reduction.FrameCentral
public import ExactDiameters.Frames.Reduction.FrameLifted

/-! # The extremal column reduces to the middle square -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Center

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {w : Interior E F} {v : Arithmetic E} {a cost depth : ℕ} {c : Chart} {labels : ByteArray}

include M in
theorem signed_slot (h : chartOK o c = true) (b : E) (hb : o.col b = 0) :
    ∃ i, i = (address c (o.block b)).id ∧ i < c.reps.size ∧ ∃ j, j < c.rows.size ∧ ∃ s,
      s < signs k ∧ o.flip s b = o.join c.reps[i]! c.rows[j]! := by
  let a := address c (o.block b)
  let j := rank c a.mask (o.row b)
  rw [chartOK, Bool.and_eq_true] at h
  have hp := Slices.spec h.1 (o.block b) (Nat.zero_le _) (by simpa using M.block_lt b)
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  have hs : a.mask < innerSigns k := hp.1.2
  have hr := all_spec (all_spec h.2 _ hs) _ (M.row_lt b)
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  refine ⟨a.id,rfl,hp.1.1,j,hr.1,?_⟩
  have eq (s : ℕ) (hs : s < signs k)
      (hm : o.block (o.flip s b) = orientBlock o (o.block b) a.mask)
      (he : o.row (o.flip s (o.join 0 (o.row b))) = c.rows[j]!) :
      ∃ s < signs k, o.flip s b = o.join c.reps[a.id]! c.rows[j]! := by
    rw [M.flip_row] at he
    have hm' : o.block (o.flip s b) = c.reps[a.id]! := hm.trans hp.2
    refine ⟨s,hs,?_⟩
    rw [← hm', ← he, M.join_eta (M.flip_zero s hb)]
  have hu := M.sign_bound _ hs
  rcases hr.2 with he|he
  · exact eq (2*a.mask) (by omega) (M.flip_block _ hs b).1 he
  · exact eq (2*a.mask+1) hu (M.flip_block _ hs b).2 he

theorem center_form (hw : Lawful M N w) (ha : 0 < a) (ha' : a < q+1)
    (hv : lastColumns z ps radius a = true) (hn : z.normal (z.col y) = z.col y)
    (ht : (get ps (z.col y)).word.length = radius) (hy : Minimal z ps y) :
    w.frame a (w.core y) = y := by
  have hc := (Bool.and_eq_true _ _ |>.mp (all_spec hv _ (N.col_lt y))).1
  have hr := (Bool.and_eq_true _ _ |>.mp (all_spec hv _ (N.col_lt (z.mirror y)))).2
  have he : z.col y = a := by
    simpa only [hn,ht,bne_self_eq_false,Bool.false_or,beq_iff_eq] using hc
  have hh : (get ps (z.col y)).score ≤ (get ps (z.col (z.mirror y))).score := hy.2.1
  rw [he] at hh
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_lt.mpr hh,false_or] at hr
  exact hw.back a (z.col (z.mirror y)) y ha' (by omega) he rfl

theorem center_handled [BEq F] [LawfulBEq F] (hw : Lawful M N w) (hv : Agrees o v)
    (hd : valid o c labels cap = true) (hc : certified o z w a cost = true)
    (ha : 0 < a) (ha' : a < q+1) (he : lastColumns z ps radius a = true)
    (hf : Recognizes N target keys accept)
    (h : check o w v c labels cost target a depth accept = true) :
    Handled z N ps target keys radius := by
  intro y hy hn hmin ht
  have hb := center_form M N hw ha ha' he hn ht hmin
  obtain ⟨i,_,hi,j,hj,s,hs,hb'⟩ :=
    signed_slot M (Bool.and_eq_true_iff.mp hd).1 (w.core y) (hw.core y)
  have hp := all_spec (Slices.spec h _ (Nat.zero_le i) (by simpa using hi)) _ hj
  have hs' : 2*s < signs (k+1) := by
    unfold signs at hs ⊢
    rw [pow_succ]
    omega
  have hhigh : High target (N.decode (z.flip (2*s) y)) := by
    unfold High
    rw [show wordLength (N.decode (z.flip (2*s) y)) = wordLength (N.decode y)
      from N.len_flip _ hs' y]
    exact hy
  apply N.named_flip hs'
  have hg : z.flip (2*s) y = w.frame a (o.join c.reps[i]! c.rows[j]!) := by
    rw [← hb',← hw.sign s hs,hb]
  rw [hg] at hhigh ⊢
  rcases Bool.or_eq_true_iff.mp hp with hp|hp
  · exact (Nat.not_lt_of_ge hhigh.1 (simple_sound M N hw hv hd hc (M.col_join _ _) hp)).elim
  exact hf _ hhigh hp

end UnitriangularModularDiameter.Exact.Frames.Relay.Center
