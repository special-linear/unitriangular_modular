module

public import FrameRise
public import ExactDiameters.Frames.Reduction.FramePrice

/-! # Descent to the leading square after a column reduction -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)

/-- Coordinate compatibility of two consecutive models. -/
structure Fits (r : Link E F) : Prop where
  zero : ∀ b, z.col (r.embed b) = 0
  eta : ∀ g, z.col g = 0 → r.embed (r.front g) = g
  same : ∀ g, leading (N.decode g) = M.decode (r.front g)

theorem leading_le (hr : Fits M N r) (h : z.col g = 0) : N.len g ≤ M.len (r.front g) := by
  have hc : lastColumn (Word.eval ([] : Word (k+2)) (q+1)) = lastColumn (N.decode g) := by
    apply N.col_eq.mp
    change z.col (N.pack 1) = _
    rw [N.pack_one,N.zero_col,N.encode,h]
  have hl := length_le_strip hc
  change wordLength (N.decode g) ≤ wordLength (M.decode (r.front g))
  simpa only [residualBlock,show Word.eval ([] : Word (k+2)) (q+1) = 1 from rfl,inv_one,
    one_mul,hr.same,List.length_nil,zero_add] using hl

theorem residual_sound (hr : Fits M N r) (hu : Agrees z u)
    (he : z.mul (get ps (z.col y)).build (z.inv (r.embed b)) = y)
    (hy : Minimal z ps y) (hn : z.normal (z.col y) = z.col y)
    (ht : (get ps (z.col y)).word.length = t)
    (h : residual z u r ps (directory z ps t) accept b = true) : accept y = true := by
  let p := get ps (z.col y)
  have hi : z.inv y = z.mul (r.embed b) (z.inv p.build) :=
    N.inv_product (b := r.embed b) (p := p) he
  have hx : entry z ps (z.col y) ∈ atV (directory z ps t) (z.row (r.embed b)) := by
    rw [directory,atV_ofFn _ (N.row_lt _),List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨z.col y, ?_,rfl⟩,?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (N.col_lt y),
        Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr hn,beq_iff_eq.mpr ht⟩⟩
    · change decide (p.score ≤ (get ps (z.col (z.mirror (z.mul (z.join 0 (z.row (r.embed b)))
        (z.inv p.build))))).score) = true
      rw [N.inverse_row (hr.zero b),← hi]
      exact decide_eq_true hy.2.2
  rw [residual,Bool.or_eq_true] at h
  rcases h with hem|h
  · rw [List.isEmpty_iff.mp hem] at hx
    contradiction
  have ha := List.all_eq_true.mp h _ hx
  change (decide ((get ps (u.col (r.embed b) (z.inv p.build))).score < p.score) ||
    (decide ((get ps (z.col (z.mirror (u.mul p.build (z.inv (r.embed b)))))).score < p.score) ||
      accept (u.mul p.build (z.inv (r.embed b))))) = true at ha
  change z.mul p.build (z.inv (r.embed b)) = y at he
  rw [hu.col, ← hi, hu.mul, he,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    decide_eq_true_eq] at ha
  exact (ha.resolve_left hy.1.not_gt).resolve_left hy.2.1.not_gt

theorem split (hr : Fits M N r) (hp : ps = plans z radius)
    (hv : all (good z ps radius) (count (k+1) q) = true) (y : F) :
    let p := get ps (z.col y)
    p.word.length ≤ radius ∧ ∃ b : E,
      z.mul p.build (z.inv (r.embed b)) = y ∧
      N.len y ≤ p.word.length + M.len b := by
  let p := get ps (z.col y)
  obtain ⟨hc,ht,_⟩ := good_spec (all_spec hv _ (N.col_lt y))
  obtain ⟨v,hv,hev⟩ := N.enc.split_off_column p.build y hc
  let a := z.inv v
  have ha : z.col a = 0 := N.inv_zero hv
  have hi : z.inv a = v := N.inv_twice _
  refine ⟨ht,r.front a,?_,?_⟩
  · rw [hr.eta _ ha,hi]
    exact hev
  · have hl : N.len y ≤ N.len p.build + N.len v := by
      rw [← hev]
      exact N.enc.len_mul _ _
    have hz : N.len a = N.len v := N.len_inv _
    refine hl.trans (Nat.add_le_add (N.plan_cost hp _).1 ?_)
    rw [← hz]
    exact leading_le M N hr ha

end UnitriangularModularDiameter.Exact.Frames.Relay
