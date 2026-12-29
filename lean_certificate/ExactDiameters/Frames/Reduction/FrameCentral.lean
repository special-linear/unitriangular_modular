module

public import FrameCenter
public import ExactDiameters.Frames.Reduction.FrameHunt

/-! # A two-sided length test for the central corner -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Center

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {w : Interior E F} {v : Arithmetic E} {a cost depth : ℕ} {c : Chart} {labels : ByteArray}

/-- Compatibility of a middle square with its two inclusions in the
larger group. -/
structure Lawful (w : Interior E F) : Prop where
  core : ∀ g, o.col (w.core g) = 0
  back : ∀ a j g, a < q+1 → j < q+1 → z.col g = a → z.col (z.mirror g) = j →
    w.frame a (w.core g) = g
  cost : ∀ b, o.col b = 0 → N.len (w.frame 0 b) ≤ M.len b
  left : ∀ a b h, z.mul (w.frame a b) (w.frame 0 h) = w.frame a (o.mul b h)
  right : ∀ a b h, z.mul (w.frame 0 b) (w.frame a h) = w.frame a (o.mul b h)
  sign : ∀ s < signs k, ∀ a b, z.flip (2*s) (w.frame a b) = w.frame a (o.flip s b)

theorem factor_cost [BEq F] [LawfulBEq F]
    (hd : certified o z w a cost = true) {x : E} (hx : x ∈ multipliers o) :
    o.col x = 0 ∧ N.len (w.frame a x) ≤ cost ∧ N.len (w.frame a (o.inv x)) ≤ cost := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at hd
  have he := all_spec hd.2 s (List.mem_range.mp hs)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  refine ⟨he.1.1.2,?_,?_⟩
  · rw [← he.1.2,N.len_flip _ he.1.1.1]
    exact (N.run_le _).trans hd.1.1
  · rw [← he.2,N.len_flip _ he.1.1.1]
    exact (N.run_le _).trans hd.1.2

theorem cheaper (hv : Agrees o v) (hd : valid o c labels cap = true)
    {x : E} (hx : o.col x = 0) (hb : o.col b = 0)
    (h : value v c labels x b + cost < target) : M.len (o.mul x b) + cost < target := by
  rw [value,hv.block,hv.row] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right (M.subgroup_bound hd _ (M.mul_zero hx hb)) _) h

theorem short_left (hw : Lawful M N w) {x : E} (hx : o.col x = 0)
    (hb : o.col b = 0) (hc : N.len (w.frame a (o.inv x)) ≤ cost)
    (h : M.len (o.mul x b) + cost < target) : N.len (w.frame a b) < target := by
  have he : o.mul (o.inv x) (o.mul x b) = b := by
    apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
    rw [M.product,M.inverse,M.product,inv_mul_cancel_left]
  have hl : N.len (z.mul (w.frame a (o.inv x)) (w.frame 0 (o.mul x b))) ≤
      N.len (w.frame a (o.inv x)) + N.len (w.frame 0 (o.mul x b)) := N.enc.len_mul _ _
  rw [hw.left,he] at hl
  have := hw.cost _ (M.mul_zero hx hb)
  omega

theorem short_right (hw : Lawful M N w) {x : E} (hx : o.col x = 0)
    (hb : o.col b = 0) (hc : N.len (w.frame a (o.inv x)) ≤ cost)
    (h : M.len (o.mul b x) + cost < target) : N.len (w.frame a b) < target := by
  have he : o.mul (o.mul b x) (o.inv x) = b := by
    apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
    rw [M.product,M.inverse,M.product,mul_inv_cancel_right]
  have hl : N.len (z.mul (w.frame 0 (o.mul b x)) (w.frame a (o.inv x))) ≤
      N.len (w.frame 0 (o.mul b x)) + N.len (w.frame a (o.inv x)) := N.enc.len_mul _ _
  rw [hw.right,he] at hl
  have := hw.cost _ (M.mul_zero hb hx)
  omega

theorem reversed_product (x b : E) :
    M.len (o.mul x b) = M.len (o.mul (o.inv b) (o.inv x)) := by
  have he : o.inv (o.mul x b) = o.mul (o.inv b) (o.inv x) := by
    apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
    rw [M.inverse,M.product,M.product,M.inverse,M.inverse,mul_inv_rev]
  rw [← he,M.len_inv]

theorem simple_sound [BEq F] [LawfulBEq F] (hw : Lawful M N w) (hv : Agrees o v)
    (hd : valid o c labels cap = true) (hc : certified o z w a cost = true)
    (hb : o.col b = 0)
    (h : simple o v c labels cost target (multipliers o) b = true) :
    N.len (w.frame a b) < target := by
  simp only [simple,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with (⟨x,hx,h⟩|⟨x,hx,h⟩)|⟨x,hx,h⟩|⟨x,hx,h⟩ <;>
    obtain ⟨hz,hl,hr⟩ := factor_cost N hc hx
  · exact short_left M N hw hz hb hr (cheaper M hv hd hz hb h)
  · exact short_right M N hw hz hb hr (cheaper M hv hd hb hz h)
  · have hh := cheaper M hv hd hz (M.inv_zero hb) h
    rw [reversed_product M,M.inv_twice] at hh
    exact short_right M N hw (M.inv_zero hz) hb (by rw [M.inv_twice]; exact hl) hh
  · have hh := cheaper M hv hd (M.inv_zero hb) hz h
    rw [reversed_product M,M.inv_twice] at hh
    exact short_left M N hw (M.inv_zero hz) hb (by rw [M.inv_twice]; exact hl) hh

end UnitriangularModularDiameter.Exact.Frames.Relay.Center
