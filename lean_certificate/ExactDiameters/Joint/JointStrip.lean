module

public import JointProduct
public import ExactDiameters.Frames.Reduction.FrameCentral

/-! # Soundness of a joint reduction of two boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {k q t cap target n i j : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic E} {r : Coordinates E F}
    {w : Center.Interior E F} {b : E} {y : F} {h : Search}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z) {c : Chart} {a : ByteArray}

/-- Relating a pair of boundary vectors to its middle block. -/
structure Laws (o : Ops k q E) (z : Ops (k+1) q F) (w : Center.Interior E F)
    (r : Coordinates E F) : Prop where
  decompose : ∀ y, z.mul (r.build (point z y)) (w.frame 0 (w.core y)) = y
  inverse : ∀ y, w.core (z.inv y) = o.inv (w.core y)
  reflect : ∀ y, w.core (z.mirror y) = r.reflect (w.core y)
  signed : ∀ i < signs k, ∀ y, w.core (z.flip (2*i) y) = o.flip i (w.core y)
  same : ∀ y, z.col (z.mirror y) % (q+1) = z.col y % (q+1)
  corner : ∀ y, (point z (z.inv y)).a = Joint.corner z r (point z y)
  column : ∀ y, (point z (z.inv y)).v =
    o.col (o.mul (o.inv (w.core y)) (r.negate (point z y).v))
  row : ∀ y, (point z (z.inv y)).s =
    o.col (o.mul (r.reflect (w.core y)) (r.negate (point z y).s))
  balance : ∀ y, ∃ i < signs (k+1), w.core (z.flip i y) = w.core y ∧
    prefer o r (point z (z.flip i y)).v = true
  positive : ∀ y, ∃ i < signs (k+1), w.core (z.flip i y) = w.core y ∧
    (point z (z.flip i y)).v = (point z y).v ∧ (point z (z.flip i y)).a ≤ (q+1)/2

theorem clear_sound [BEq F] [LawfulBEq F] {f : Path (k+1)} {p : Point} {l : Cut k E}
    (h : clear o z w r p f = some l) :
    o.col l.clear = 0 ∧ N.len (run z f) ≤ l.cost ∧ z.mul (run z f) (r.build p) = w.frame 0 l.clear := by
  rw [clear] at h
  split at h
  · next hv =>
      simp only [Bool.and_eq_true,beq_iff_eq] at hv
      cases h
      exact ⟨hv.1,N.run_le _,hv.2⟩
  contradiction

theorem drops_sound [BEq E] [BEq F] [LawfulBEq F] (hw : Center.Lawful M N w)
    (hr : Laws o z w r) (hu : Agrees o u) (hd : valid o c a cap = true)
    (hs : drops u c a target (reductions o z w r h (point z y) n) (w.core y) = true) :
    N.len y < target := by
  obtain ⟨l,hl,hh⟩ := List.any_eq_true.mp hs
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp (compressed hl)
  let f := trail k (q+1) h (point z y) i
  obtain ⟨hz,hc,he⟩ := clear_sound N hi
  have ha := Center.cheaper M hu hd hz (hw.core y)
    (show value u c a l.clear (w.core y) + l.cost < target by
      rw [Nat.add_comm]; exact of_decide_eq_true hh)
  have hm := hw.cost _ (M.mul_zero hz (hw.core y))
  have eq : z.mul (run z f) y = w.frame 0 (o.mul l.clear (w.core y)) := by
    rw [← hw.left,← he]
    apply Function.LeftInverse.injective (show Function.LeftInverse N.pack N.decode from N.encode)
    rw [N.product,N.product,N.product,mul_assoc,
      ← N.product (r.build (point z y)) (w.frame 0 (w.core y)),hr.decompose]
  have hl : N.len y ≤ N.len (run z f) + N.len (z.mul (run z f) y) := N.enc.undo_le _ _
  rw [eq] at hl
  change N.len (run z f) ≤ l.cost at hc
  omega

theorem entry_of_high [BEq E] [BEq F] (hr : Laws o z w r)
    (hv : high ps t (z.col y) = true) (hs : high ps t (z.col (z.mirror (z.inv y))) = true) :
    entry o z w r ps t h n (point z y) =
      let cs := reductions o z w r h (point z y) n
      ⟨true,(point z (z.inv y)).a,(cs.head?.map Cut.cost).getD 100,cs⟩ := by
  have he := hr.same (z.inv y)
  simp only [entry,← hr.corner]
  simp only [point,Nat.mod_add_div,hv,ite_true,← he,hs]

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
