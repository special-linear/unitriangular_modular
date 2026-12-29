module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Doubles
public import FixedModulusAsymptotics.Upper.Ternary.Triple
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

namespace Conflict

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three Pending

abbrev V := Triple.Vec

variable (f : Read) (B : Columns)


structure Chart where
  map : V →ₗ[R] Col
  reads : ∀ z, f (map z) = Triple.f z

def chartMap (a b e : Col) : V →ₗ[R] Col where
  toFun x := x.1 • (a-e) + x.2.1 • (b-e) + x.2.2 • e
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' t x := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,
      smul_add,smul_smul]

theorem chart (a b e : Col) (ha : f a = 1) (hb : f b = 1) (he : f e = 1) :
    ∃ C : Chart f, C.map Triple.A = a ∧ C.map Triple.B = b ∧ C.map Triple.E = e := by
  refine ⟨⟨chartMap a b e,?_⟩,?_⟩
  · intro x; simp [chartMap,ha,hb,he,Triple.f]
  · simp [chartMap,Triple.A,Triple.B,Triple.E]

def level (C : Chart f) (p : R) (h : V) := (-p) • C.map h
def control (p r v a t : R) : Tap := ⟨p*r*v,p*r*a,r*t⟩

theorem flip_level (C : Chart f) (j : ℕ) {p r : R} (hr : r ≠ 0) {h : V} {s : Sum}
    (hs : s.H = level f C p h) (z : V) (x : R) :
    (step B j (r • C.map z) s (p*r*x)).H = level f C p (h-x • z) := by
  have he : p*r*x*r = p*x := by rw [mul_right_comm _ x,mul_assoc p r r,inv3 _ hr,mul_one]
  rw [step,hs,level,level,map_sub,map_smul,smul_smul,he]
  module

theorem read_level (C : Chart f) (p : R) (h : V) :
    f (level f C p h) = -p * Triple.f h := by simp [level,C.reads]

theorem normalize (C : Chart f) {p : R} (hp : p ≠ 0) {h : V} {s : Sum}
    (hs : s.H = level f C p h) : reset f s = C.map (Triple.f h • h) := by
  rw [reset,hs,read_level,level,smul_smul,map_smul,mul_right_comm,neg_mul_neg,inv3 _ hp,
    one_mul]

theorem column_entry (C : Chart f) (j : ℕ) {p r : R} (hp : p ≠ 0) {s : Sum}
    (z h : V) (v a : R)
    (hs : (step B j (r • C.map z) s (p*r*v)).H = level f C p h) :
    entry (r • C.map z) s (p*r*v) (p*r*a) = r • C.map (z+a • h) := by
  change _ - (p*r*a) • (step B j (r • C.map z) s (p*r*v)).H = _
  rw [hs,level,smul_smul,show p*r*a * -p = -(r*a) by
    rw [mul_neg,show p*r*a*p=p*p*(r*a) by ring,inv3 _ hp,one_mul],neg_smul,sub_neg_eq_add,
    map_add,map_smul,smul_add,smul_smul]

theorem scaled_output (C : Chart f) (z y : V) (r : R) :
    emit f (C.map y) (r • C.map z) = r • C.map (Triple.output y z) := by
  rw [emit,map_smul,smul_eq_mul,C.reads,Triple.output,map_sub,map_smul,smul_sub,smul_smul]

theorem scaled_move (C : Chart f) (z y : V) {r : R} (hr : r ≠ 0) (t : R) :
    move f (C.map y) (r • C.map z) (r*t) =
      C.map (y+t • Triple.output y z) := by
  rw [move,scaled_output,smul_smul,mul_right_comm,inv3 _ hr,one_mul,map_add,map_smul]

def loss (r p v a z t x : R) :=
  Triple.mismatch v a + paid (x+p*r*v) + Triple.mismatch z t

theorem scaled_miss (x y r : R) (hr : r ≠ 0) : miss (r*x) (r*y) = Triple.mismatch x y := by
  simp [miss,Triple.mismatch,hr]

theorem scaled_single (C : Chart f) (j : ℕ) {p r : R} (hp : p ≠ 0) (hr : r ≠ 0)
    {s : Sum} (z h y : V) (v a t : R) (ha : a ≠ 0) (ht : t ≠ 0)
    (hs : (step B j (r • C.map z) s (p*r*v)).H = level f C p h) :
    let b := z+a • h
    let o := Triple.output y b
    SweepPlan f B j [r • C.map z] (step B j (r • C.map z) s (p*r*v)) s (C.map y)
      (C.map (y+t • o)) [r • C.map o] (loss r p v a (Triple.f b) t (s.Y j)) := by
  have hh := single f B j (r • C.map z) (C.map y) s (p*r*v) (p*r*a) (r*t)
    (mul_ne_zero (mul_ne_zero hp hr) ha) (mul_ne_zero hr ht)
  simp only [surcharge,column_entry f B C j hp _ _ _ _ hs,scaled_move f C _ _ hr,
    scaled_output,map_smul,smul_eq_mul,C.reads,scaled_miss _ _ r hr,
    scaled_miss _ _ _ (mul_ne_zero hp hr)] at hh
  exact hh

theorem scaled_end (C : Chart f) (p r : R) (hr : r ≠ 0)
    (v : V) (s : Sum) (hs : s.H = level f C p v) (hp : p ≠ 0) (hv : Triple.f v ≠ 0) :
    ready f s ∧ r • (r • C.map v) = C.map v := by
  rw [ready,hs,read_level,smul_smul,inv3 _ hr,one_smul]
  exact ⟨mul_ne_zero (neg_ne_zero.mpr hp) hv,rfl⟩

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
