module

public import ExactDiameters.Lifts.ModEightSolve

/-! # Screening lifts by inverse rows and word parity

Write a candidate as P B⁻¹. Its inverse is B P⁻¹. Consequently the
first row of B determines the entire first row of the inverse candidate.
The subgroup label for B also records the parity needed for the test. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ModEightBall

open Fin.CommRing

set_option autoImplicit false

theorem shade_len (b : E) : shade b = len b % 2 := by
  have h := congrArg ZMod.val (parity_length (by decide : 2 ∣ 8) (decode b))
  simp only [parity, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc, ZMod.val_natCast] at h
  exact h

theorem shade_mul (b c : E) : shade (mul b c) = (shade b + shade c) % 2 := by
  let sum (x : E) := x.a01+x.a12+x.a23+x.a34+x.a45
  have he : sum (mul b c) = sum b + sum c := by simp only [sum, mul]; ac_rfl
  change (sum (mul b c)).val % 2 = ((sum b).val % 2 + (sum c).val % 2) % 2
  rw [he]
  exact (by decide : ∀ x y : R, (x+y).val % 2 = (x.val % 2 + y.val % 2) % 2) _ _

private theorem inv_mul (b c : E) : inv (mul b c) = mul (inv c) (inv b) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
  rw [decode_inv, decode_mul, decode_mul, decode_inv, decode_inv, mul_inv_rev]

theorem inv_twice (b : E) : inv (inv b) = b := by
  apply Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
  rw [decode_inv, decode_inv, inv_inv]

private theorem zero_digits {b : E} (hb : col b = 0) :
    b.a05 = 0 ∧ b.a15 = 0 ∧ b.a25 = 0 ∧ b.a35 = 0 ∧ b.a45 = 0 := by
  unfold col at hb
  repeat' apply And.intro
  all_goals apply Fin.ext; change _ = 0; omega

theorem inv_zero {b : E} (hb : col b = 0) : col (inv b) = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := zero_digits hb
  simp [col,inv,h0,h1,h2,h3,h4]

theorem row_product {b : E} (hb : col b = 0) (c : E) :
    col (mirror (mul (rowOnly (row b)) c)) = col (mirror (mul b c)) := by
  have hd : (rowOnly (row b)).a01 = b.a01 ∧ (rowOnly (row b)).a02 = b.a02 ∧
      (rowOnly (row b)).a03 = b.a03 ∧ (rowOnly (row b)).a04 = b.a04 := by
    simp only [rowOnly, row, digit, Fin.ext_iff]
    repeat' apply And.intro
    all_goals omega
  obtain ⟨h1,h2,h3,h4⟩ := hd
  simp only [col, mirror, mul, h1, h2, h3, h4, (zero_digits hb).1]
  rfl

theorem possible_of_least {b y : E} {p : Lift} (hb : col b = 0)
    (hy : Least y) (ht : price y = p.first.length) (he : mul p.build (inv b) = y) :
    possible (row b) p = true := by
  have h := hy (mirror (inv y)) ((len_mirror _).trans (len_inv _))
  rw [ht, ← he, inv_mul, inv_twice] at h
  simp only [possible, row_product hb, decide_eq_true_eq]
  exact h

end UnitriangularModularDiameter.Exact.ModEightBall
