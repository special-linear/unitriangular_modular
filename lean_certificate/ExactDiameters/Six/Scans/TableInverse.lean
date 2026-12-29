module

public import SixTables
public import ExactDiameters.Six.Scans.DirectArithmetic
public import ExactDiameters.Six.Chart.FoldedRow
import Mathlib.Tactic.Ring

/-! # Splitting the inverse-row computation -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables

set_option autoImplicit false

open Direct Fin.CommRing

variable {q : ℕ}

private def pair (x y : R q) := pushDigit x (pushDigit y 0)

private def digits (x y z w : R q) := pushDigit x (pushDigit y (pair z w))

private theorem split (x y z w : R q) :
    digits x y z w = pair x y + (q+1)^2 * pair z w := by
  unfold digits pair pushDigit
  ring

private theorem represents (i : ℕ) (hi : i < width q) :
    ∃ x y z w : R q, i = digits x y z w := by
  let a := dropDigit q i
  let b := dropDigit q a
  let c := dropDigit q b
  have hc : dropDigit q c = 0 := by
    simp only [c,b,a,dropDigit,Nat.div_div_eq_div_mul]
    apply Nat.div_eq_of_lt
    simpa only [width,show (q+1)^4 = (q+1)*(q+1)*(q+1)*(q+1) by ring] using hi
  have step (j : ℕ) : pushDigit (head (q := q) j) (dropDigit q j) = j :=
    Nat.mod_add_div _ _
  refine ⟨head i,head a,head b,head c,?_⟩
  unfold digits pair
  rw [← hc,step]
  unfold c b a
  rw [step,step,step]

private theorem inverse_as_row (h r : ℕ) :
    inverseRow q h r = row (inv (join q h r)) := by
  simp only [inverseRow,row,inv,push_inj,and_true,eq_self]
  repeat' apply And.intro
  all_goals first | trivial | ring

private theorem linear (h : ℕ) (x y z w : R q) :
    sumRow q (adds q) (inverseRow q h (pair x y)) (inverseRow q h ((q+1)^2 * pair z w)) =
      inverseRow q h (digits x y z w) := by
  have lo : pair x y = digits x y 0 0 := by simp [digits,pair,pushDigit]
  have hi : (q+1)^2 * pair z w = digits 0 0 z w := by
    rw [split]; simp [pair,pushDigit]
  rw [sumRow_eq,lo,hi,inverse_as_row,inverse_as_row,plus_rows,inverse_as_row]
  simp only [row,inv,join,digits,pair,head_push,drop_push,push_inj,
    add_zero,neg_zero,zero_mul,sub_zero,and_true,eq_self]
  repeat' apply And.intro
  all_goals first | trivial | ring

theorem inverseRows_eq (q h : ℕ) :
    inverseRows q h (adds q) =
      Vector.ofFn (n := width q) (fun i => inverseRow q h i.val) := by
  have hp : 0 < (q+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  have he (i : Fin (width q)) :
      sumRow q (adds q) (inverseRow q h (i.val%(q+1)^2))
        (inverseRow q h ((q+1)^2*(i.val/(q+1)^2))) = inverseRow q h i.val := by
    obtain ⟨x,y,z,w,hx⟩ := represents i.val i.isLt
    have hl : pair x y < (q+1)^2 :=
      push_lt (n := 1) x (push_lt (n := 0) y (by simp))
    rw [hx,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add,← split]
    exact linear h x y z w
  unfold inverseRows
  apply congrArg Vector.ofFn
  funext i
  have hi : i.val / (q+1)^2 < (q+1)^2 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    simpa only [width,show (q+1)^4 = (q+1)^2*(q+1)^2 by ring] using i.isLt
  rw [atN_ofFn _ (Nat.mod_lt i.val hp),atN_ofFn _ hi]
  exact he i

end UnitriangularModularDiameter.Exact.FoldedSix.Packed.Tables
