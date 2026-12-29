module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Route
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}


def face (p : ℕ) : Col →ₗ[R] Col where
  toFun x i := if i < p then x i else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' t x := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

/-- Index p is reserved for the normalized input of the row sweep. -/
def full (p : I) : (I → R) →ₗ[R] Col where
  toFun x i := if h : i ≤ d then if i = p.val then 0 else x ⟨i,Nat.lt_succ_of_le h⟩ else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' t x := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split_ifs <;> simp

def head (p : I) := (face p.val).comp (full p)
def grid (g : G) (p : I) : Columns := fun j =>
  if h : j ≤ d ∧ p.val < j then full p (C g ⟨j,Nat.lt_succ_of_le h.1⟩) else fun i => if i = j then 1 else 0

def top (g : G) (p : I) (j : I) := head p (C g j)
def region (g : G) (p j : I) := seg p j (top g p)
def source (g : G) (p j : I) := seg p j (fun i => full p (C g i))

theorem face_app (x : Col) (m i : ℕ) : face m x i = if i < m then x i else 0 := rfl
theorem head_app (x : I → R) (p i : I) : head p x i.val = if i < p then x i else 0 := by
  by_cases hi : i < p
  · have hh : i.val ≠ p.val := (show i.val < p.val from hi).ne
    simp [head,face,full,hi,hh,Fin.lt_def.mp hi,show i.val ≤ d by omega]
  simp [head,face,hi,show ¬i.val < p.val from hi]

theorem grid_app {l : I} (h : p < l) : grid g p l.val = full p (C g l) := by
  simp [grid,Fin.lt_def.mp h,show l.val ≤ d by omega]

theorem grid_tri (g : G) (p : I) : Chain.Tri (grid g p) := by
  constructor
  · intro j
    rw [grid]; split
    · rename_i h
      simp [full,C,h.1,h.2.ne',matrix_diagonal]
    simp
  intro i j hij
  rw [grid]; split
  · rename_i h
    by_cases hj : j ≤ d
    · have hlt : (⟨i,Nat.lt_succ_of_le h.1⟩ : I) < ⟨j,Nat.lt_succ_of_le hj⟩ := hij
      simp [full,hj,C,matrix_of_lt g hlt]
    simp [full,hj]
  simp [hij.ne']

theorem head_eq {x y : I → R} (h : ∀ i ≤ p, x i = y i) : head p x = head p y := by
  funext k
  by_cases hk : k < d+1
  · let i : I := ⟨k,hk⟩
    change head p x i.val = head p y i.val
    rw [head_app,head_app]; split
    · exact h i (by omega)
    rfl
  simp [head,face,show ¬ k < p.val by omega]

theorem region_map : region g p j = (source g p j).map (face p.val) := by
  simp [region,source,seg,List.map_ofFn,Function.comp_def,top,head]

def frame (a p : ℕ) : Submodule R Col where
  carrier := {x | ∀ i, i < a ∨ p ≤ i → x i = 0}
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  zero_mem' := by simp
  smul_mem' := by intro r x hx i hi; simp [hx i hi]

theorem frame_face {x : Col} (h : x ∈ frame a k) : face k x = x := by
  funext i
  rw [face_app]; split
  · rfl
  exact (h i (.inr (by omega))).symm

theorem top_frame (hg : Fixed a g) (hj : p < j) : top g p j ∈ frame a p.val := by
  intro i hi
  by_cases h : i < p.val
  · let u : I := ⟨i,by omega⟩
    have hu : u < p := h
    change head p (C g j) u.val = 0
    rw [head_app,ite_eq_left hu,C,hg u (by simp [u]; omega),Matrix.one_apply_ne (hu.trans hj).ne]
  simp [top,head,face,h]

def Reach (g H : G) (n : ℕ) := ∀ b, Cost H b → Cost g (b+n)

theorem Reach.trans {z : Unitriangular d 3} {m : ℕ} (h : Reach g H n)
    (h' : Reach H z m) : Reach g z (n+m) := by
  intro b hb
  exact (h _ (h' b hb)).weaken (by omega)

theorem Reach.weaken {m : ℕ} (h : Reach g H n) (hm : n ≤ m) : Reach g H m :=
  fun _ hb => (h _ hb).weaken (by omega)

theorem scratch {y : Col} (hg : Fixed a g) (ht : Tail j.val g)
    (ha : a ≤ p.val) (hk : p.val ≤ a+k) (hj : p ≤ j) (hy : y ∈ frame a p.val) :
    ∃ H, Reach g H (k*budget 3 k) ∧ Fixed a H ∧ Tail j.val H ∧ full p (C H p) = y ∧
      ∀ l, p < l → C H l = C g l := by
  obtain ⟨V,hc,hV,hv,ho⟩ := set_column g p (fun i => y i.val - matrix g i p) k (by
    intro i hi
    have h := hg i (by omega)
    simp [h,hy i.val (.inl (by omega)),Matrix.one_apply_ne (show i ≠ p by omega)])
  refine ⟨g*V,?_,?_,ht.mul (hV.mono hj),?_,fun l hl => ho l hl.ne'⟩
  · intro n hn
    have h := hn.mul hc.inv; rwa [mul_inv_cancel_right] at h
  · intro i hi
    funext l
    by_cases hl : l = p
    · subst l; rw [hv,ite_eq_left (by omega),hg i hi,hy i.val (.inl hi),
        Matrix.one_apply_ne (show i ≠ p by omega)]; ring
    exact (congrFun (ho l hl) i).trans (congrFun (hg i hi) l)
  funext i
  by_cases hi : i < p.val
  · have hk' : i ≤ d := by omega
    simp [full,hi.ne,hk',C,hv,Fin.lt_def,hi]
  rw [hy i (.inr (by omega))]
  by_cases h : i ≤ d
  · by_cases he : i = p.val
    · simp [full,he]
    simp [full,h,he,C,matrix_of_lt (g*V) (show p < (⟨i,Nat.lt_succ_of_le h⟩ : I) from lt_of_le_of_ne (by exact le_of_not_gt hi) (fun h => he (congrArg Fin.val h.symm)))]
  simp [full,h]

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
