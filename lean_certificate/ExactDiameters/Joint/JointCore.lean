module

public import ExactDiameters.Joint.JointStrip

/-! # Inversion on the middle square and the two corner coefficients -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {k q t cap target n i j : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic E} {r : Coordinates E F}
    {w : Center.Interior E F} {b : E} {y : F} {h : Search}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z) {c : Chart} {a : ByteArray}

include M in
theorem cancel_value (x : E) : o.mul (o.inv x) x = o.zero := by
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  rw [M.product,M.inverse,inv_mul_cancel,← M.pack_one,M.restore]

include M N in
theorem middle_inverse (hz : w.core z.zero = o.zero)
    (hp : ∀ g h, w.core (z.mul g h) = o.mul (w.core g) (w.core h))
    (y : F) : w.core (z.inv y) = o.inv (w.core y) := by
  have he : o.mul (w.core (z.inv y)) (w.core y) = o.mul (o.inv (w.core y)) (w.core y) := by
    rw [← hp,cancel_value N,hz,cancel_value M]
  have hh := congrArg M.decode he
  rw [M.product,M.product] at hh
  simpa only [M.encode] using congrArg M.pack (mul_right_cancel hh)

theorem frame_inv (hw : Center.Lawful M N w) (hz : w.frame 0 o.zero = z.zero)
    (b : E) : z.inv (w.frame 0 b) = w.frame 0 (o.inv b) := by
  have he : z.mul (z.inv (w.frame 0 b)) (w.frame 0 b) =
      z.mul (w.frame 0 (o.inv b)) (w.frame 0 b) := by
    rw [cancel_value N,hw.left,cancel_value M,hz]
  have hh := congrArg N.decode he
  rw [N.product,N.product] at hh
  simpa only [N.encode] using congrArg N.pack (mul_right_cancel hh)

theorem inverse_corner (hw : Center.Lawful M N w) (hz : w.frame 0 o.zero = z.zero)
    (hx : ∀ x g, z.col (z.mul (w.frame 0 x) g) % (q+1) = z.col g % (q+1))
    (hp : ∀ y, z.mul (r.build (point z y)) (w.frame 0 (w.core y)) = y)
    (y : F) : (point z (z.inv y)).a = corner z r (point z y) := by
  have he : z.inv y = z.mul (w.frame 0 (o.inv (w.core y))) (z.inv (r.build (point z y))) := by
    rw [← frame_inv M N hw hz]
    apply Function.LeftInverse.injective (show Function.LeftInverse N.pack N.decode from N.encode)
    rw [N.product,N.inverse,N.inverse,N.inverse,← mul_inv_rev,← N.product,hp]
  change z.col (z.inv y) % (q+1) = _
  rw [he,hx]
  rfl

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
