module

public meta import FixedModulusAsymptotics.Upper.Sweeps.Act
public import FixedModulusAsymptotics.Upper.Sweeps.Act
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

namespace Sweep

open Binary Finset


namespace Five

open Track

instance prime : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev R := ZMod 5

theorem unit : Rule 5 := by unfold Rule; native_decide

def nz (r : R) : ℕ := if r = 0 then 0 else 1

def next (s t : R) : R := if s = 0 then t else s

def first : List R → R
  | [] => 0
  | s::xs => next s (first xs)

def rear : List R → R
  | [] => 0
  | s::xs => next (rear xs) s

def reps : List R → ℕ
  | [] => 0
  | s::xs => same s (first xs) + reps xs

def price (xs : List R) := 7*xs.length + 2*(xs.map nz).sum - reps xs

theorem same_zero (x : R) : same x 0 = 0 ∧ same 0 x = 0 := by revert x; native_decide

theorem reps_le (xs : List R) : reps xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons r xs ih => rw [reps,List.length_cons]; unfold same; split <;> omega

theorem ends (xs : List R) : first xs = 0 ↔ rear xs = 0 := by
    induction xs with
    | nil => simp [first,rear]
    | cons a xs ih =>
      rw [first,rear]
      unfold next
      split_ifs <;> simp_all

theorem append_info (xs : List R) (r : R) :
    rear (xs++[r]) = next r (rear xs) ∧ first (xs++[r]) = next (first xs) r ∧
    reps (xs++[r]) = reps xs + same (rear xs) r := by
  induction xs with
  | nil => simp [first,rear,next,reps,(same_zero _).1,(same_zero _).2]; exact Eq.symm
  | cons x xs ih =>
    have he' := ends xs
    obtain ⟨ha,hb,hc⟩ := ih
    simp only [List.cons_append,rear,first,reps,ha,hb,hc]
    by_cases h : first xs = 0
    · simp [next,h,he'.mp h,(same_zero _).1,(same_zero _).2,add_comm]
      split <;> simp_all [(same_zero _).1,(same_zero _).2]
    have h' := mt he'.mpr h
    simp [next,h,h',add_assoc]
    split_ifs <;> simp_all

theorem price_end (xs : List R) (r : R) :
    price (xs++[r]) + same r (rear xs) = price xs + 7 + 2*nz r := by
  have eq : ∀ a b : R, same a b = same b a := by native_decide
  have := reps_le xs
  have := reps_le (xs++[r])
  simp only [List.length_append,List.length_singleton,(append_info xs r).2.2] at this
  simp only [price,List.length_append,List.length_singleton,List.map_append,List.map_singleton,
    List.sum_append,List.sum_singleton,(append_info xs r).2.2,eq r (rear xs)]
  omega

/-- Twice the mean charge for the two image carriers. -/
def image (z : R) := charge 1 z + charge 1 (3*z)

/-- Reserve two half-taps when the current carrier forces the
nonpreferred magnitude at the next visible position. -/
def due (h a r z x : R) :=
  let b := r-a*h
  if r = 0 then (1-nz z)+2*same b x
  else if b = 0 then 0
  else if mag b = mag r then 2
  else if b = -2*r ∧ (same r x = 1 ∨ z ≠ 0) then 0
  else if b = 2*r ∧ same r x = 0 ∧ z ≠ 0 then 0
  else 10

def corr (h a r v : R) := (r/h-a)*v

theorem control : ∀ h a r z s t y : R, a ≠ 0 → (h = 0 → r = 0) →
    ∃ v : R, v ≠ 0 ∧ (h+v*s = 0 → s = 0) ∧
      2*(mag (v*a) + mag (corr h a r v)) + image z + same r (next s y) +
        due (h+v*s) v⁻¹ s (t+v) y ≤ 7+2*nz r + due h a r z (next s y) := by
  native_decide

theorem begin_due : ∀ r x : R, due r 1 r 1 x = 0 := by native_decide
theorem correction : ∀ h a r v : R, v ≠ 0 → (h = 0 → r = 0) →
    r - a*h + corr h a r v * (-(v⁻¹*h)) = 0 ∧
    (r = 0 → corr h a r v = -(a*v)) ∧ (r = a*h → h ≠ 0 → corr h a r v = 0) := by
  native_decide

end Five

end Sweep

end UnitriangularModularDiameter.FixedModulus
