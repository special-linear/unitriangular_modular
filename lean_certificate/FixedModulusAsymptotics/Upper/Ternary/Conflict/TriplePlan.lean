module

public meta import FixedModulusAsymptotics.Upper.Ternary.Conflict.Units
public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Units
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

set_option maxHeartbeats 4000000

open Sweep.Three Pending

variable (f : Read) (B : Columns)


def tripleLeft (j : ℕ) (z u t : Col) (s : Sum) (p a b d : R) (v : V) :=
  step B j z (step B (j+1) u (step B (j+2) t s (p*d*v.2.2)) (p*b*v.2.1)) (p*a*v.1)

def triplePrice (j : ℕ) (s : Sum) (p a b d : R) (c : Triple.Control) :=
  let v := c.col
  let y := add B s.Y (j+2) (p*d*v.2.2)
  c.base + paid ((add B y (j+1) (p*b*v.2.1)) j + p*a*v.1) +
    paid (y (j+1)+p*b*v.2.1) + paid (s.Y (j+2) + p*d*v.2.2)

theorem entries : Triple.table.all (fun c =>
    decide (c.outputs.2.2 = 0 ∨ c.outputs.2.2 = c.outputs.2.1 ∨
      c.outputs.2.2 = -c.outputs.2.1)) = true := by native_decide

theorem two (C : Chart f) (a b d : R) (hb : b ≠ 0) (hd : d ≠ 0)
    (c : Triple.Control) (hc : c ∈ Triple.table) :
    ∃ k, Paint [a • C.map c.outputs.1,b • C.map c.outputs.2.1,d • C.map c.outputs.2.2] 2 k := by
  obtain h|h|h := of_decide_eq_true (List.all_eq_true.mp entries c hc)
  · rw [h,map_zero,smul_zero]
    exact ⟨0,.single _ (.single _ (.blank .nil))⟩
  · rw [h]
    have he : d • C.map c.outputs.2.1 = (d*b) • (b • C.map c.outputs.2.1) := by
      rw [smul_smul,mul_assoc,inv3 _ hb,mul_one]
    rw [he]
    exact ⟨1,.single _ (.double _ _ (mul_ne_zero hd hb) .nil)⟩
  rw [h,map_neg,smul_neg,← neg_smul]
  have he : -d • C.map c.outputs.2.1 = (-d*b) • (b • C.map c.outputs.2.1) := by
    rw [smul_smul,mul_assoc,inv3 _ hb,mul_one]
  rw [he]
  exact ⟨1,.single _ (.double _ _ (mul_ne_zero (neg_ne_zero.mpr hd) hb) .nil)⟩

theorem realize (C : Chart f) (j : ℕ) (s : Sum) (p a b d : R)
    (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hs : s.H = level f C p Triple.E) (c : Triple.Control) (hc : c ∈ Triple.table) :
    let z := a • C.map Triple.A
    let u := b • C.map Triple.B
    let t := d • C.map Triple.B
    let r := tripleLeft B j z u t s p a b d c.col
    ready f r ∧ Pack f B j [z,u,t] r s 2 (triplePrice B j s p a b d c) false := by
  have hc' := List.all_eq_true.mp Triple.controls c hc
  unfold Triple.valid at hc'
  dsimp only at hc'
  apply of_decide_eq_true at hc'
  obtain ⟨⟨h1,h2,h3⟩,⟨g1,g2,g3⟩,hl,hr,ho,hq,hk,_⟩ := hc'
  have e3 := flip_level f B C (j+2) hd hs Triple.B c.col.2.2
  have e2 := flip_level f B C (j+1) hb e3 Triple.B c.col.2.1
  have e1 := flip_level f B C j ha e2 Triple.A c.col.1
  refine ⟨(scaled_end f C p a ha _ _ e1 hp hl).1,?_⟩
  intro y hy
  rw [hy rfl,tripleLeft,normalize f C hp e1,normalize f C hp hs,
    show Triple.f Triple.E = 1 by rfl,one_smul]

  let H3 := Triple.E - c.col.2.2 • Triple.B
  let H2 := H3 - c.col.2.1 • Triple.B
  let H1 := H2 - c.col.1 • Triple.A
  let Z1 := Triple.A + c.temp.1 • H1
  let Z2 := Triple.B + c.temp.2.1 • H2
  let Z3 := Triple.B + c.temp.2.2 • H3
  let Y0 := Triple.f H1 • H1
  let O1 := Triple.output Y0 Z1
  let Y1 := Y0 + c.sweep.1 • O1
  let O2 := Triple.output Y1 Z2
  let Y2 := Y1 + c.sweep.2.1 • O2
  let O3 := Triple.output Y2 Z3
  have w1 := scaled_single f B C j hp ha _ _ Y0 _ _ _ h1 g1 e1
  have w2 := scaled_single f B C (j+1) hp hb _ _ Y1 _ _ _ h2 g2 e2
  have w3 := scaled_single f B C (j+2) hp hd _ _ Y2 _ _ _ h3 g3 e3
  have hh := w1.append f B (w2.append f B w3)
  change Y2 + c.sweep.2.2 • O3 = Triple.E at hq
  rw [hq] at hh
  obtain ⟨k,he⟩ := two f C a b d hb hd c hc
  change (O1,O2,O3) = c.outputs at ho
  rw [← ho] at he
  refine ⟨_,_,_,hh,he,?_⟩
  apply le_trans (sub_le_self _ (mul_nonneg (by norm_num [beta]) (Nat.cast_nonneg k)))
  apply Nat.cast_le.mpr
  rw [← hr] at hk
  simp only [loss,triplePrice,step,Triple.dist] at hk ⊢
  omega

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
