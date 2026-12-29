module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.TriplePlan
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

variable (f : Read) (B : Columns)


def link (i : Last ℕ) (j : ℕ) (z : R) (u : Col) := z + i.r * form B i.loc j u

theorem affine (j : ℕ) (z u t : Col) (s : Sum) (p a b d : R)
    (hz : f z = a) (hu : f u = b) (i : Last ℕ) (X Y Z : R) :
    let l := tripleLeft B j z u t s p a b d (X,Y,Z)
    let r := step B (j+2) t s (p*d*Z)
    f l.H + i.r * form B i.loc j l.Y =
      p*a*link B i j a (B j)*X + p*b*link B i j b (B (j+1))*Y +
        (f r.H + i.r*form B i.loc j r.Y) := by
  simp only [tripleLeft,step,map_add,map_smul,smul_eq_mul,hz,hu,form_add,link]
  ring

theorem paid_norm (x y r : R) (hr : r ≠ 0) :
    paid (x+r*y) = if y = -r*x then 1 else 0 := by
  have he : x+r*y = 0 ↔ y = -r*x := by revert x y r; decide
  simp only [paid,he]

theorem priced (j : ℕ) (s : Sum) (p a b d : R)
    (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃ k q r l : R, ∀ c : Triple.Control, c.col.2.2 = Triple.last k →
      triplePrice B j s p a b d c = Triple.cost c q r l := by
  let k := p*d*s.Y (j+2)
  let y := add B s.Y (j+2) (p*d*Triple.last k)
  refine ⟨k,-(p*a)*(p*b)*B (j+1) j,-(p*a)*y j,-(p*b)*y (j+1),?_⟩
  intro c hc
  have hk : Triple.last k ≠ -(p*d)*s.Y (j+2) := by
    rw [neg_mul]
    exact (show ∀ z : R, Triple.last z ≠ -z by decide) k
  simp only [triplePrice,hc,paid_norm _ _ _ (mul_ne_zero hp hd),ite_eq_right hk,add_zero,
    paid_norm _ _ _ (mul_ne_zero hp hb),paid_norm _ _ _ (mul_ne_zero hp ha),Triple.cost]
  have he : -(p*a)*add B y (j+1) (p*b*c.col.2.1) j =
      -(p*a)*(p*b)*B (j+1) j*c.col.2.1 + -(p*a)*y j := by unfold Conflict.add; ring
  dsimp only [y] at he
  rw [he]

theorem triple (j : ℕ) (z u t : Col) (s : Sum) (i : Last ℕ) (hs : ready f s)
    (hz : f z ≠ 0) (hu : f u ≠ 0) (ht : Same u t)
    (hl : link B i j (f z) (B j) ≠ 0 ∨ link B i j (f u) (B (j+1)) ≠ 0) :
    ∃ r, ready f r ∧ (Pack f B j [z,u,t] r s 2 1 false ∨
      (Pack f B j [z,u,t] r s 2 2 false ∧ test B j (some i) (f r.H) r.Y)) := by
  obtain ⟨d,hd,ht⟩ := ht
  have hd' : f t ≠ 0 := by rw [ht,map_smul,smul_eq_mul]; exact mul_ne_zero hd hu
  let p := -f s.H
  have hp : p ≠ 0 := neg_ne_zero.mpr hs
  obtain ⟨C,hA,hB,hE⟩ := chart f (f z • z) (f u • u) (reset f s)
    (by simpa using inv3 _ hz) (by simpa using inv3 _ hu) (reset_one f hs)
  have he : s.H = level f C p Triple.E := by
    simp [level,hE,p,reset,smul_smul,inv3 _ hs]
  have ha : f z • C.map Triple.A = z := by rw [hA,smul_smul,inv3 _ hz,one_smul]
  have hb : f u • C.map Triple.B = u := by rw [hB,smul_smul,inv3 _ hu,one_smul]
  have hD : f t • C.map Triple.B = t := by
    rw [ht,map_smul,smul_eq_mul,mul_smul,hb]
  obtain ⟨k,q,r,l,hk⟩ := priced B j s p (f z) (f u) (f t) hp hz hu hd'
  let a := p*f z*link B i j (f z) (B j)
  let b := p*f u*link B i j (f u) (B (j+1))
  let e := step B (j+2) t s (p*f t*Triple.last k)
  have hn : a ≠ 0 ∨ b ≠ 0 := by simpa [a,b,hp,hz,hu] using hl
  obtain ⟨c,hc,hh⟩ := List.any_eq_true.mp (Triple.matched k q r l a b
    (f e.H + i.r*form B i.loc j e.Y) hn)
  obtain ⟨hc',hc''⟩ := of_decide_eq_true hh
  have hm := realize f B C j s p (f z) (f u) (f t) hp hz hu hd' he c hc
  rw [ha,hb,hD,hk _ hc'] at hm
  refine ⟨_,hm.1,?_⟩
  rcases hc'' with h|⟨h,h'⟩
  · exact .inl (hm.2.mono f B (by exact_mod_cast h))
  refine .inr ⟨hm.2.mono f B (by exact_mod_cast h),i,rfl,Or.inl ?_⟩
  have hi := affine f B j z u t s p (f z) (f u) (f t) rfl rfl i c.col.1 c.col.2.1 c.col.2.2
  unfold e at h'
  rw [← hc'] at h'
  exact ne_of_eq_of_ne hi h'

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
