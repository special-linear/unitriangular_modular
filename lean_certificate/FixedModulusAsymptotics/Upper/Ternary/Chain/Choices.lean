module

public meta import FixedModulusAsymptotics.Upper.Ternary.Chain.Reaction
public import FixedModulusAsymptotics.Upper.Ternary.Chain.Reaction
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


def chooseT (s : State) (A x y a : R) :=
  if x ≠ 0 then x else
    if y = 0 then if s.D = A then (-1:R) else 1
    else if s.m = 0 then y*a else if a = y then -1 else 1

def prior (s : State) (A x y a : R) :=
  if x ≠ 0 then shift s A x y else a - chooseT s A x y a * y

theorem scalar_choices : ∀ (m : Count) (p h : Bool) (D A x y a : R),
    let s : State := ⟨m,p,h,D⟩
    let t := chooseT s A x y a
    let z := prior s A x y a
    allowed (resets s x y) a →
      allowed m z ∧ t ≠ 0 ∧ (x ≠ 0 → t = x) ∧
      y-x*z = second s A x y ∧
      z + t*second s A x y = x*y + a := by
  native_decide

theorem keep_D : ∀ D A : R, D ≠ 0 →
    D - (if D = A then (-1:R) else 1)*A ≠ 0 := by decide

def nextD (d : Data) (s : State) (A x y a : R) :=
  let t := chooseT s A x y a
  let b := prior s A x y a
  if second s A x y = 0 then d.D b - t*(A-x*d.D b)
  else second s A x y*t

def nextL (d : Data) (j : ℕ) (s : State) (A x y : R) :=
  if second s A x y = 0 then extend d.L j (A-x*d.D (shift s A x y))
  else atPos j (second s A x y)

def next (d : Data) (j : ℕ) (ban : Bool) (A x y : R) : Data :=
  let s := d.state j
  let q := response j d.q (second s A x y) (hit s ban A x y)
  ⟨q,resets s x y,d.h+x*y,nextD d s A x y,
    if q.isSome then nextL d j s A x y else 0⟩

theorem step_D (d : Data) (j : ℕ) (A x y : R) :
    let s := d.state j
    let D' := nextD d s A x y 0
    (second s A x y = 0 →
      (if x = 0 then s.D else if s.m = 0 then -s.D-A*x else 0) ≠ 0 → D' ≠ 0) ∧
    (second s A x y ≠ 0 → resets s x y = 0 → D' ≠ 0) := by
  let s := d.state j
  constructor
  · intro he hh
    by_cases hx : x = 0
    · have hy : y = 0 := by simpa [second,hx] using he
      simp only [hx,ite_true] at hh
      subst x y
      simpa [nextD,prior,chooseT,second,Data.state] using keep_D _ A hh
    have hm : d.m = 0 := by
      by_contra hn
      simp [Data.state,hx,hn] at hh
    have hp : ∀ z t : R, t ≠ 0 → ∀ A : R, z - t*(A-t*z) = -z - A*t := by decide
    simp only [nextD,he,ite_true]
    simp [prior,chooseT,hx,shift,Data.state,hm,hp _ _ hx] at hh ⊢
    exact hh
  intro he hz
  have hx : x ≠ 0 := by
    intro hx
    have hy : y ≠ 0 := by simpa [second,hx] using he
    have h1 : ∀ m : Count, mark m ≠ 0 := by decide
    simp [resets,hx,hy,h1] at hz
  simp only [nextD,he,ite_false,chooseT,hx,ne_eq,not_false_eq_true,ite_true]
  exact mul_ne_zero he hx

theorem step_affine (h : Good d j) (ban : Bool) (A x y : R) :
    let r := next d j ban A x y
    r.m = 1 → r.q ≠ none → ∀ t, t ≠ 0 → r.D t = r.D 0 + t := by
  intro r hm hp t ht
  have hx : x = 0 := by
    by_contra hn
    simp [r,next,resets,hn] at hm
  subst x
  by_cases hy : y = 0
  · have hm' : d.m = 1 := by simpa [r,next,resets,hy,Data.state] using hm
    have hp' : d.q ≠ none := by simpa [r,next,hy,second,response] using hp
    simp [r,next,nextD,second,prior,chooseT,hy,h.affine hm' hp' t ht]
    ring
  have hm' : d.m = 0 := by
    apply (show ∀ m : Count, mark m = 1 → m = 0 by decide)
    simpa [r,next,resets,hy,Data.state] using hm
  simp [r,next,nextD,second,chooseT,hy,Data.state,hm',← mul_assoc,inv3 _ hy]


theorem next_good (h : Good d j) (ban : Bool) (A x y : R) :
    let r := next d j ban A x y
    Good r (j+1) ∧ stronger (r.state (j+1)) (change (d.state j) ban A x y) := by
  let s := d.state j
  let b := hit s ban A x y
  let w := second s A x y
  let r := next d j ban A x y
  obtain ⟨hv,hs,hp,hn⟩ := response_info h w b
  change r.q.isSome = _ at hp
  change near (j+1) r.q = _ at hn
  obtain ⟨h0,h1⟩ := step_D d j A x y
  have he : (r.state (j+1)).ok := by
    unfold State.ok
    change near (j+1) r.q → r.q.isSome ∧ (r.m = 0 → r.D 0 ≠ 0)
    rw [hp,hn]
    by_cases hw : w = 0
    · simp [hw]
    simp only [hw,ite_false]
    exact fun h => ⟨h,h1 hw⟩
  refine ⟨⟨hv,hs,step_affine h ban A x y,he⟩,?_⟩
  change stronger (r.state (j+1)) (change s ban A x y)
  change stronger ⟨r.m,r.q.isSome,near (j+1) r.q,r.D 0⟩ (change s ban A x y)
  simp only [stronger,hp,hn,change]
  by_cases hw : second s A x y = 0
  · have hh : w = 0 := hw
    simp only [hw,hh,ite_true]
    exact ⟨rfl,rfl,trivial,fun _ _ => h0 hw⟩
  change w ≠ 0 at hw
  by_cases hh : b = true
  · simp [show second s A x y ≠ 0 from hw,show hit s ban A x y = true from hh,hw,hh]
    rfl
  have hb : b = false := Bool.eq_false_iff.mpr hh
  simp only [show second s A x y ≠ 0 from hw,show hit s ban A x y = false from hb,
    hw,hb,ite_false,Bool.false_eq_true]
  exact ⟨rfl,rfl,rfl,fun _ hm _ => h1 hw hm⟩


end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
