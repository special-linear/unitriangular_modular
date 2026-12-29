module

public import ExactDiameters.Six.Chart.FoldedSolve
import Mathlib.Tactic.Ring

/-! # Splitting row arithmetic into two independent pairs of digits -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

open Fin.CommRing

variable {q : ℕ}

private def pair (x y : R q) := pushDigit x (pushDigit y 0)

private theorem pair_lt (x y : R q) : pair x y < (q+1)^2 :=
  push_lt (n := 1) x (push_lt (n := 0) y (by simp))

private theorem sum_pair (x y u v : R q) :
    sum2 q (pair x y) (pair u v) = pair (x+u) (y+v) := by
  have hm (a b : R q) : pair a b % (q+1) = a.val :=
    congrArg Fin.val (head_push a (pushDigit b 0))
  have hd (a b : R q) : pair a b / (q+1) = b.val := by
    change dropDigit q (pushDigit a (pushDigit b 0)) = b.val
    rw [drop_push, pushDigit, Nat.mul_zero, Nat.add_zero]
  dsimp only [sum2]
  rw [hm, hm, hd, hd, pair, pushDigit, pushDigit, Nat.mul_zero, Nat.add_zero (y+v).val]
  rfl

private theorem entry_add {x y : ℕ} (hx : x < (q+1)^2) (hy : y < (q+1)^2) :
    ((adds q)[x]!)[y]! = sum2 q x y := by
  simp [adds, getElem!_pos, hx, hy]

private theorem split_four (x y z w : R q) :
    pushDigit x (pushDigit y (pushDigit z (pushDigit w 0))) =
      pair x y + (q+1)^2 * pair z w := by
  unfold pair pushDigit
  ring

theorem plus_rows (b c : E q) :
    plus q (adds q) (row b) (row c) = pushDigit (b.a01+c.a01)
      (pushDigit (b.a02+c.a02) (pushDigit (b.a03+c.a03) (pushDigit (b.a04+c.a04) 0))) := by
  have h (x y z w : R q) :
      (pair x y + (q+1)^2 * pair z w) / (q+1)^2 = pair z w := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.succ_pos _)), Nat.div_eq_of_lt (pair_lt _ _), zero_add]
  have h' (x y z w : R q) :
      (pair x y + (q+1)^2 * pair z w) % (q+1)^2 = pair x y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pair_lt _ _)]
  simp only [plus, row, split_four, h, h', entry_add (pair_lt _ _) (pair_lt _ _), sum_pair]

theorem inverseRow_eq {b : E q} (hb : col b = 0) :
    inverseRow q (block b) (row b) = row (inv b) := by
  dsimp only [inverseRow]
  rw [join_eta hb]
  simp only [row, inv, push_inj, and_true, eq_self]
  repeat' apply And.intro
  all_goals first | trivial | ring

theorem shift_eq {b : E q} (hb : col b = 0) (p : Lift q) :
    plus q (adds q) (shift p (block b)) (inverseRow q (block b) (row b)) =
      row (mul p.build (inv b)) := by
  have hz : head (q := q) 0 = 0 := by apply Fin.ext; simp [head]
  have hd : dropDigit q 0 = 0 := Nat.zero_div _
  rw [inverseRow_eq hb, shift, plus_rows]
  simp only [row, mul, inv, join, block, head_push, drop_push, hd, hz, neg_zero,
    zero_mul, sub_zero, add_zero, push_inj, and_true, eq_self]
  repeat' apply And.intro
  all_goals first | trivial | ac_rfl

variable {b y : E q} {ps : Plans q} {p : Lift q}

theorem corner_tail (hb : col b = 0) (he : mul p.build (inv b) = y) :
    pushDigit (corner p (row b)) (tail p (block b)) = col (inv y) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col hb
  rw [← he, inv_mul, inv_twice]
  simp only [corner, tail, col, suffix, join, block, row, mul, head_push, drop_push,
    h0,h1,h2,h3,h4,zero]

theorem before_eq (hb : col b = 0) (he : mul p.build (inv b) = y)
    (hs : p.score ≤ (get ps (col (mirror (inv y)))).score) : before ps p (row b) = true := by
  rw [← he, inv_mul, inv_twice] at hs
  unfold before
  apply decide_eq_true
  simpa only [col, mirror, mul, row, join, zero, head_push, drop_push, (zero_col hb).1] using hs

theorem after_eq (hb : col b = 0) (he : mul p.build (inv b) = y)
    (hs : p.score ≤ (get ps (col (mirror y))).score) : after ps p (row y) = true := by
  have hc : y.a05 = p.build.a05 := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col (inv_zero hb)
    rw [← he]
    simp [mul, h0,h1,h2,h3,h4]
  unfold after
  apply decide_eq_true
  simpa only [col, mirror, row, join, head_push, drop_push, hc] using hs

end UnitriangularModularDiameter.Exact.FoldedSix
