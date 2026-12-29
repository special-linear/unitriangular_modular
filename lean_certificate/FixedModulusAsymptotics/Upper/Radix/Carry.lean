module

public import FixedModulusAsymptotics.Upper.Radix.Recoding
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false


namespace Radix

open Paths


namespace Lift

open Binary

variable {m : ℕ}
local notation "Z" => ZMod m

variable {b B : ℕ}

namespace Book

variable (W : Book b)


variable {T A H l h : ℕ} {v : Vec b}

/-- Weight the ith cell by (2T)^(i+1). During at most T taps the
normalized height grows by at most 1/T of its initial bound per tap. -/
def Fit (T A H l : ℕ) (v : Vec b) : Prop :=
  ∀ i, A*(v i).natAbs ≤ (T+l)*H*(2*T)^(i.val+1)

theorem Fit.actOne (hv : Fit T A H l v) (ha : A ≤ H) (hl : l < T)
    (a : Letter b) : Fit T A H (l+1) (act a 1 v) := by
  intro i
  have hp : A*(prev 1 v i).natAbs ≤ (T+l)*H*(2*T)^i.val := by
    unfold prev
    split
    next hi =>
      have hh := hv ⟨i.val-1,by omega⟩
      simp only [Nat.sub_add_cancel hi] at hh
      exact hh
    next hi =>
      rw [show i.val = 0 by omega,pow_zero,mul_one,Int.natAbs_one,mul_one]
      exact ha.trans (Nat.le_mul_of_pos_left H (by omega))
  unfold act
  split
  · have hu : (((a.2:ℤ):ℤ) * prev 1 v i).natAbs = (prev 1 v i).natAbs := by
      rcases Int.units_eq_one_or a.2 with he|he <;> simp [he]
    refine le_trans (Nat.mul_le_mul_left A (Int.natAbs_add_le _ _)) ?_
    simp only [Int.cast_id,hu,Nat.mul_add]
    refine (Nat.add_le_add (hv i) hp).trans ?_
    have hl' : T+l ≤ 2*T := by omega
    rw [pow_succ]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right ((2*T)^i.val)
      (Nat.mul_le_mul_right H hl')) _).trans_eq (by ring)
  · exact (hv i).trans (by gcongr; omega)

theorem Fit.word (hv : Fit T A H l v) (ha : A ≤ H) (w : Word b)
    (hl : l + w.length ≤ T) : Fit T A H (l+w.length) (run w 1 v) := by
  induction w generalizing l v with
  | nil => exact hv
  | cons a w ih =>
    rw [List.length_cons] at *
    rw [show l+(w.length+1) = l+1+w.length by omega]
    exact ih (hv.actOne ha (by omega) a) (by omega)

theorem carry_succ (j : ℕ) (v : Vec b) :
    W.carry (j+1) v = W.up (W.carry j v) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => exact ih _

theorem oneGroup (v : Vec b) (H h : ℕ) (hh' : 19^h ≤ H)
    (hv : Fit (h*(9*b)) 1 H 0 v) :
    Fit (h*(9*b)) (19^h) H (h*(9*b)) (W.carry h v) := by
  let T := h*(9*b)
  have aux (j : ℕ) (hj : j ≤ h) :
      Fit T (19^j) H (j*(9*b)) (W.carry j v) := by
    induction j with
    | zero => simpa [carry,T] using hv
    | succ j ih =>
      rw [W.carry_succ]
      let y := W.carry j v
      have hw : (W.w y).inverse.length ≤ 9*b := by
        simpa [Word.inverse,w] using W.limit (digit y)
      have hl : j*(9*b) + (W.w y).inverse.length ≤ T := by
        have := Nat.mul_le_mul_right (9*b) hj
        rw [Nat.succ_mul] at this
        exact (Nat.add_le_add_left hw _).trans this
      have ha : 19^j ≤ H := le_trans (by gcongr; omega : 19^j ≤ 19^h) hh'
      have hw' := (ih (by omega)).word ha _ hl
      intro i
      rw [pow_succ, Nat.mul_assoc]
      have he := congrArg Int.natAbs (W.exact_div y i)
      rw [Int.natAbs_mul] at he
      change 19^j * (19*(W.up y i).natAbs) ≤ _
      rw [show 19*(W.up y i).natAbs = _ from he]
      refine (hw' i).trans ?_
      rw [Nat.succ_mul j]; gcongr
  exact aux h le_rfl


theorem carry_add (k t : ℕ) (v : Vec b) :
    W.carry (k+t) v = W.carry t (W.carry k v) := by
  induction k generalizing v with
  | zero => simp [carry]
  | succ k ih => rw [Nat.succ_add,carry,carry,ih]

theorem price_add (k t : ℕ) (v : Vec b) :
    W.price (k+t) v = W.price k v + W.price t (W.carry k v) := by
  induction k generalizing v with
  | zero => simp [price,carry]
  | succ k ih => rw [Nat.succ_add,price,price,carry,ih,Nat.add_assoc]

/-- At fixed block size the carry needs only one bit per group plus
a fixed number of initial planes, uniformly in the modulus. -/
def extra (h b : ℕ) := (h*(9*b))*2*(2*(h*(9*b)))^b

theorem small (hb : 0 < b) (hh : 0 < h) (g : ℕ) (v : Vec b)
    (hv : ∀ i, (v i).natAbs ≤ 19^(h*g)*2) (i : Fin b) :
    (W.carry (h*g) v i).natAbs < 2^(g + extra h b) := by
  let T := h*(9*b)
  have ht : 0 < T := by unfold T; positivity
  have aux (g y : ℕ) (v : Vec b) (hy : 0 < y)
      (hv : Fit T 1 (19^(h*g)*y) 0 v) :
      Fit T 1 (2^g*y) 0 (W.carry (h*g) v) := by
    induction g generalizing y v with
    | zero => simpa [carry] using hv
    | succ g ih =>
      rw [show h*(g+1) = h+h*g by ring,W.carry_add,pow_succ,show 2^g*2*y = 2^g*(2*y) by ring]
      apply ih _ _ (by positivity)
      rw [show h*(g+1) = h+h*g by ring,pow_add] at hv
      have hh' : 19^h ≤ 19^h*19^(h*g)*y := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
      have hr := W.oneGroup v _ h hh' hv
      intro j
      rw [one_mul]
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 19^h)
      refine (hr j).trans_eq ?_
      unfold T; ring
  have hf : Fit T 1 (19^(h*g)*2) 0 v := by
    intro j
    rw [one_mul]
    exact (hv j).trans ((Nat.le_mul_of_pos_left _ (show 0 < T+0 by omega)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have he := aux g 2 v (by decide) hf i
  rw [one_mul,add_zero] at he
  refine he.trans_lt ?_
  have hi : (2*T)^(i.val+1) ≤ (2*T)^b := by gcongr; omega
  rw [pow_add _ g]
  refine (Nat.mul_le_mul_left _ hi).trans_lt ?_
  rw [show T*(2^g*2)*(2*T)^b = 2^g*extra h b by unfold extra T; ring]
  exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)


end Book

end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
