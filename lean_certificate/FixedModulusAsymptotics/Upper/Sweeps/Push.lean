module

public import FixedModulusAsymptotics.Upper.Sweeps.Local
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

variable {d m : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)
local notation "R" => ZMod m

open Paths

theorem Tail.mono {g : Unitriangular d m} {q t : ℕ} (h : Tail q g) (ht : q ≤ t) :
    Tail t g := fun j hj => h j (by omega)

def mag (a : R) := min a.val (m-a.val)

theorem signed [NeZero m] (a : R) : ∃ z : ℤ, (z : R) = a ∧ z.natAbs = mag a := by
  by_cases h : a.val ≤ m - a.val
  · exact ⟨(a.val : ℤ),by simp,by rw [Int.natAbs_natCast,mag,min_eq_left h]⟩
  refine ⟨-((m-a.val : ℕ):ℤ),?_,by simp [mag,min_eq_right (le_of_not_ge h)]⟩
  rw [Int.cast_neg,Int.cast_natCast,Nat.cast_sub a.val_lt.le]
  simp

/-- Add one edge to both sweeps. The new correction is performed before
the old word, and the provisional step after it. -/
theorem push [NeZero m] (g V : G) (e : Fin d) (δ z : R)
    {n : ℕ} (hc : Cost V n) (ht : Tail e.val V) :
    ∃ W : G, Cost W (n+mag δ+mag z) ∧ Tail e.succ.val W ∧
      (∀ j, j < e.succ → C (g*W) j = C (g*V) j) ∧
      (∀ b, matrix (g*W) b e.succ =
        matrix g b e.succ + δ * matrix g b e.castSucc + z * matrix (g*V) b e.castSucc) ∧
      ∀ p ≤ e.val, Fixed p V → Fixed p W := by
  obtain ⟨a,rfl,ha⟩ := signed δ
  obtain ⟨b,rfl,hb⟩ := signed z
  have he : e.val < e.succ.val := by simp
  refine ⟨X e a * V * X e b,by
    rw [← ha,← hb,add_comm n]
    exact ((costX e a).mul hc).mul (costX e b),
    ((tailX e a he).mul (ht.mono he.le)).mul (tailX e b he),?_⟩
  have hh (j : I) (hj : j < e.succ) :
      C (g*X e a*V) j = C (g*V) j := by
    funext l
    change (matrix (g*X (m := m) e a) * matrix V) l j = (matrix g * matrix V) l j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    by_cases h : k = e.succ
    · subst k; rw [matrix_of_lt _ hj,mul_zero,mul_zero]
    rw [other _ _ _ _ _ h]
  refine ⟨?_,?_,fun p hp hf => ((fixedX p e hp a).mul hf).mul (fixedX p e hp b)⟩
  · intro j hj
    funext l
    rw [← mul_assoc,← mul_assoc]
    exact (other _ _ _ _ _ hj.ne).trans (congrFun (hh j hj) l)
  intro l
  rw [← mul_assoc,← mul_assoc,col]
  have hu : matrix (g*X e a*V) l e.succ = matrix (g*X e a) l e.succ :=
    congrFun (cancel _ _ (ht _ he) _) l
  have hv : matrix (g*X e a*V) l e.castSucc = matrix (g*V) l e.castSucc :=
    congrFun (hh _ (by simp [Fin.lt_def])) l
  rw [hu,hv,col]

/-- Window (p,j) in increasing order. -/
def win {α : Type} (p j : I) (f : I → α) :=
  List.ofFn fun l : Fin (j.val-p.val-1) => f ⟨p.val+1+l.val,by omega⟩

@[simp] theorem win_length {α : Type} (p j : I) (f : I → α) :
    (win p j f).length = j.val-p.val-1 := by simp [win]

theorem win_end {α : Type} (p : I) (e : Fin d) (h : p < e.castSucc) (f : I → α) :
    win p e.succ f = win p e.castSucc f ++ [f e.castSucc] := by
  simp [Fin.lt_def] at h
  apply List.ext_getElem
  · simp; omega
  intro i hi hj
  rw [List.getElem_append]
  split
  · simp [win]
  rename_i hle
  simp at hi hj hle
  simp [win]
  congr 1
  apply Fin.ext
  simp; omega

theorem win_eq {α : Type} {p j : I} {f g : I → α}
    (h : ∀ l, p < l → l < j → f l = g l) : win p j f = win p j g := by
  unfold win
  congr 1
  funext l
  apply h <;> simp [Fin.lt_def] <;> omega

end Sweep

end UnitriangularModularDiameter.FixedModulus
