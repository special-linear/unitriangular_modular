module

public meta import FixedModulusAsymptotics.Upper.Ternary.Chain.DirectPath
public import FixedModulusAsymptotics.Upper.Ternary.Chain.DirectPath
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

namespace Chain

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Conflict Pending.Graph

variable {f g : Read} {B C : Columns} {i j n : ℕ} {u U z : Col} {l : List Col}
    {d d' : Data} {x y : R} {price : ℚ} {sealed : Bool}

def stronger (s t : State) :=
  s.m = t.m ∧ s.pending = t.pending ∧ s.adj = t.adj ∧
  (t.pending → t.m = 0 → t.D ≠ 0 → s.D ≠ 0)

theorem stronger.credit_le {s t : State} (h : stronger s t) (k : Depth) (b : Bool) :
    credit k s b ≤ credit k t b := by
  obtain ⟨m,p,a,e⟩ := s
  obtain ⟨m',p',a',e'⟩ := t
  change m=m' ∧ p=p' ∧ a=a' ∧ _ at h
  obtain ⟨rfl,rfl,rfl,hh⟩ := h
  have he : ∀ (k : Depth) (m : Count) (p a b : Bool) (x y : R),
      (p → m = 0 → y ≠ 0 → x ≠ 0) →
      credit k ⟨m,p,a,x⟩ b ≤ credit k ⟨m,p,a,y⟩ b := by native_decide
  exact he k m p a b e e' hh

theorem stronger.direct_le {s t : State} (h : stronger s t) (k : Depth) :
    directA k s ≤ directA k t := by
  obtain ⟨m,p,a,e⟩ := s
  obtain ⟨m',p',a',e'⟩ := t
  change m=m' ∧ p=p' ∧ a=a' ∧ _ at h
  obtain ⟨rfl,rfl,rfl,hh⟩ := h
  have he : ∀ (k : Depth) (m : Count) (p a : Bool) (x y : R),
      (p → m = 0 → y ≠ 0 → x ≠ 0) →
      directA k ⟨m,p,a,x⟩ ≤ directA k ⟨m,p,a,y⟩ := by native_decide
  exact he k m p a e e' hh

theorem stronger.trans {r s t : State} (h : stronger r s) (h' : stronger s t) : stronger r t :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.1.trans h'.2.2.1,fun hp hm hd =>
    h.2.2.2 (h'.2.1.trans hp) (h'.1.trans hm) (h'.2.2.2 hp hm hd)⟩

theorem stronger.forget_eq {s t : State} (h : stronger s t) : forget s = forget t := by
  rw [forget,forget,h.1,h.2.1]

def atPos (j : ℕ) (r : R) : Read where
  toFun Y := r * Y j
  map_add' Y W := by rw [Pi.add_apply,mul_add]
  map_smul' t Y := by simp [mul_left_comm]

def extend (L : Read) (j : ℕ) (r : R) := L + atPos j r

theorem line_extend (d : Data) (hv : Valid d.q j)
    (h : ∀ W, line d.q C j W = d.L W) (r : R) (hr : d.q ≠ none → d.L (C j) = r)
    (W : Col) (hn : d.q ≠ none) :
    line d.q C (j+1) W = extend d.L j r W := by
  specialize hr hn
  cases he : d.q with
  | none => contradiction
  | some p =>
    rw [line,form,ite_eq_left (hv p he).1,mul_add,mul_left_comm _ (W j)]
    have hh (Y : Col) : p.r*form C p.loc j Y = d.L Y := by
      simpa only [line,he] using h Y
    simp [hh,hr,extend,atPos,mul_comm]

theorem extend_eval (L : Read) (Y Z : Col) (j : ℕ) (x t : R)
    (he : Y j = 0) (hz : Z j = 1) :
    extend L j (L (tailCol x Z Y)) (advanceY x t Z Y) =
      L Y - t * L (tailCol x Z Y) := by
  have h3 (z : R) : z+z = -z := by revert z; decide
  have hd : advanceY x t Z Y j = t := by simp [advanceY,tailCol,hz,he]
  rw [extend,LinearMap.add_apply,show atPos j _ (advanceY x t Z Y) =
    L (tailCol x Z Y) * t from congrArg (L (tailCol x Z Y) * ·) hd,
    advanceY,map_add,map_smul,smul_eq_mul,mul_comm (L _),add_assoc,h3,sub_eq_add_neg]

theorem shift_ok : ∀ (m : Count) (p a : Bool) (D A x y : R), x ≠ 0 →
    let s : State := ⟨m,p,a,D⟩
    allowed m (shift s A x y) ∧ (m = 2 → second s A x y = 0) := by native_decide

theorem shift_case (d : Data) (j : ℕ) (A x y : R) (hx : x ≠ 0) :
    allowed d.m (shift (d.state j) A x y) ∧ (d.m = 2 → second (d.state j) A x y = 0) :=
  shift_ok _ _ _ _ _ _ _ hx

theorem actual_coeff (h : Good d j) (hn : d.q ≠ none) (hx : x ≠ 0)
    (A y : R) (hs : second (d.state j) A x y ≠ 0) :
    A - x*d.D (shift (d.state j) A x y) = coeff (d.state j) A x y := by
  obtain ⟨ht,hh⟩ := shift_case d j A x y hx
  by_cases hm : d.m = 0
  · rw [coeff,show shift (d.state j) A x y = 0 by simpa [allowed,hm] using ht,add_zero]
    rfl
  have h2 : d.m ≠ 2 := fun h2 => hs (hh h2)
  have he : d.m = 1 := (show ∀ m : Count, m ≠ 0 → m ≠ 2 → m = 1 by decide) _ hm h2
  rw [coeff,h.affine he hn _ (by simpa [allowed,he] using ht)]
  rfl

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
