module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Program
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


abbrev Space := Submodule R Col

def Held (W : Space) (l : List Col) := ∀ z ∈ l, z ∈ W

@[simp] theorem held_cons {W : Space} {z : Col} {l : List Col} :
    Held W (z::l) ↔ z ∈ W ∧ Held W l := by simp [Held]

@[simp] theorem held_append {W : Space} {l r : List Col} :
    Held W (l++r) ↔ Held W l ∧ Held W r := by simp [Held,or_imp,forall_and]

def reduce (W : Space) (f : Read) := W ⊓ LinearMap.ker f

/-- Normalize the suffix sum when its phase is nonzero. On the invisible
suffix the sum itself serves as the input to the next segment. -/
def turn (f : Read) (s : Sum) := (if f s.H = 0 then (1:R) else f s.H) • s.H

theorem turn_mem {W : Space} {s : Sum} (f : Read) (h : s.H ∈ W) : turn f s ∈ W :=
  W.smul_mem _ h

theorem turn_ready {f : Read} {s : Sum} (h : ready f s) : turn f s = reset f s := by
  rw [turn,ite_eq_right h]; rfl

theorem turn_off {f : Read} {s : Sum} (h : f s.H = 0) : turn f s = s.H := by
  rw [turn,ite_eq_left h,one_smul]

/-- The two passes agree on the preliminary columns and the boundary data.
The parameter n counts the surcharge above three operations per site. -/
def Joint (f : Read) (B : Columns) (i : ℕ) (l : List Col) (r s : Sum) (o : List Col) (n : ℕ) :=
  ∃ tmp b c, Program B i l r s tmp b ∧ Route (turn f r) tmp (turn f s) o c ∧
    b+c ≤ 3*l.length+n

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}

theorem Joint.length (h : Joint f B i l r s o n) : o.length = l.length := by
  obtain ⟨_,_,_,hp,hr,_⟩ := h
  have hp' : ∀ {i l r s o n}, Program B i l r s o n → o.length = l.length := by
    intro i l r s o n h; induction h <;> simp_all only [List.length_append,List.length_singleton]
  have hr' : ∀ {y l u o n}, Route y l u o n → o.length = l.length := by
    intro y l u o n h; induction h <;> simp_all only [List.length_cons]
  exact (hr' hr).trans (hp' hp)

theorem Joint.nil (f : Read) (B : Columns) (i : ℕ) (s : Sum) :
    Joint f B i [] s s [] 0 := ⟨[],0,0,.start _,.nil _,le_rfl⟩

theorem Joint.append {l' o' : List Col} {t : Sum}
    (h : Joint f B i l r s o n) (h' : Joint f B (i+l.length) l' s t o' k) :
    Joint f B i (l++l') r t (o++o') (n+k) := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := h
  obtain ⟨_,_,_,ha',hb',hc'⟩ := h'
  exact ⟨_,_,_,ha.append ha',hb.append hb',by simp; omega⟩

def retract (f : Read) (D : Col) : Col →ₗ[R] Col where
  toFun x := x - f x • D
  map_add' x y := by simp only [map_add,add_smul]; abel
  map_smul' t x := by simp [smul_sub,smul_smul]

def trim (P : Col →ₗ[R] Col) (s : Sum) : Sum := ⟨s.Y,P s.H⟩

theorem trim_step (P : Col →ₗ[R] Col) {z : Col} (h : P z = z) (v : R) :
    trim P (step B i z s v) = step B i z (trim P s) v := by simp [trim,step,h]

theorem trim_entry (P : Col →ₗ[R] Col) {z : Col} (h : P z = z) (v a : R) :
    P (entry z s v a) = entry z (trim P s) v a := by simp [entry,trim,h]

theorem in_space {y u : Col} (h : SweepPlan f B i l r s y u o n) (hl : Held W l)
    (hs : s.H ∈ W) : r.H ∈ W := by
  induction h with
  | nil => exact hs
  | cons x _ _ _ ih =>
    rw [held_cons] at hl
    exact W.add_mem (ih hl.2 hs) (W.smul_mem _ hl.1)

/-- Lift an abstract sweep to its two matrix programs along any linear
map fixing the input columns and the kernel of the selected functional. -/
theorem realize_plan {y u : Col} {P : Col →ₗ[R] Col}
    (h : SweepPlan f B i l r s y u o n) (hl : Held W l)
    (hp : ∀ z ∈ l, P z = z) (hk : ∀ z, f z = 0 → P z = z)
    (hs : s.H ∈ W) (hy : y ∈ W) (hy' : f y = 1) :
    r.H ∈ W ∧ Held (reduce W f) o ∧
      ∃ tmp b c, Program B i l (trim P r) (trim P s) tmp b ∧
        Route (P y) tmp (P u) o c ∧ b+c ≤ 3*l.length+n := by
  induction h with
  | nil => exact ⟨hs,by simp [Held],[],0,0,.start _,.nil _,le_rfl⟩
  | @cons j l out z y u s r n x ha ht h ih =>
    obtain ⟨hz,hl⟩ := held_cons.mp hl
    have hh := in_space h hl hs
    have hstep : (step B j z s x.v).H ∈ W := W.add_mem hh (W.smul_mem _ hz)
    let e := entry z s x.v x.a
    have he : emit f y e ∈ W :=
      W.sub_mem (W.sub_mem hz (W.smul_mem _ hstep)) (W.smul_mem _ hy)
    have he' : f (emit f y e) = 0 := emit_zero _ hy'
    have hmv : Conflict.move f y e x.t ∈ W := W.add_mem hy (W.smul_mem _ he)
    have hmv' : f (Conflict.move f y e x.t) = 1 := by rw [Conflict.move,map_add,map_smul,he',hy']; simp
    obtain ⟨_,ho,tmp,b,c,hm,hu,hc⟩ := ih hl (fun z hz => hp _ (List.mem_cons_of_mem _ hz)) hs hmv hmv'
    have hz' := hp z (by simp)
    rw [trim_step P hz']
    have hv : Chain.tailCol (f e) (entry z (trim P s) x.v x.a) (P y) = emit f y e := by
      rw [← trim_entry P hz',← hk _ he']
      exact (show P (entry z s x.v x.a) - f e • P y = P (e - f e • y) by
        rw [map_sub,map_smul])
    rw [show P (Conflict.move f y (entry z s x.v x.a) x.t) =
        Chain.advanceY (f e) x.t (entry z (trim P s) x.v x.a) (P y) by
      rw [Chain.advanceY,hv,Conflict.move,map_add,map_smul,hk _ he']] at hu
    have hx := Route.cons (f e) x.t ht hu
    rw [hv] at hx
    refine ⟨hstep,held_cons.mpr ⟨⟨he,he'⟩,ho⟩,_,_,_,Program.first (v := x.v) ha hm,hx,?_⟩
    · simp only [trim,surcharge,List.length_cons]; unfold e; omega

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
