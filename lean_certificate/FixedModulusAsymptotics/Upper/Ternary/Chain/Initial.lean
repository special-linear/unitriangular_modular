module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Collision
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


def seed (h : R) : Data := ⟨none,0,h,fun _ => 0,0⟩

def early (f g : Read) (B : Columns) (i : ℕ) (u U : Col) (l : List Col) (n : ℕ)
    (price : ℚ) (h : R) (cold : Bool) :=
  DoneAt f g B i u U l n price (seed h) cold true

theorem seed_good (j : ℕ) (h : R) : Good (seed h) j := by
  constructor <;> simp [seed,Valid,Stripped,Data.state,State.ok,near]

theorem Closed.slot (hc : Closed g C i l n price) (z : Col) :
    Closed g C i (l++[z]) (n+1) (price+1) := by
  intro s hs
  by_cases hz : g z = 0
  · have hh := hc.nothing.hide hz s hs
    rw [end_far (by simp [Far])] at hh
    exact hh.mono (by linarith)
  exact (preferred hc.accept hz hs).mono (add_le_add le_rfl (by exact_mod_cast paid_le _))

def firstT (x : R) := if x = 0 then (1:R) else x
def nextH (h x y : R) := if x = 0 then h+y else x*y
def nextCold (cold : Bool) (x : R) := cold && decide (x = 0)

variable {h : R} {cold : Bool}

theorem early.one (hd : early f g B i u U l n price h cold)
    (hb : Tri B) (hx : f z = x) (hy : g z = y) :
    early f g B i u U (l++[z]) (n+1) (price+1) (nextH h x y) (nextCold cold x) := by
  intro a ha
  have ha' : a = 0 := by simpa [allowed,seed] using ha
  subst a
  obtain ⟨o,w,Y,P,H,hY,hg,hl,hp⟩ := hd 0 (by simp [allowed,seed])
  have ht : signOK (f z) (firstT x) := by rw [hx]; by_cases hr : x = 0 <;> simp [hr,signOK,firstT]
  refine ⟨_,_,_,_,H.push z _ ht,?_,?_,by simp [seed],?_⟩
  · rw [show i+(l++[z]).length = i+l.length+1 by simp [add_assoc]]
    exact advanced hb hY _ _
  · intro hn
    by_cases hz : x = 0
    · have he : cold = false := by simpa [nextCold,hz] using hn
      simp [advanceY,hx,hz,firstT,tailCol,hg he,seed,nextH,hy]
    rw [hx,firstT,ite_eq_right hz,advanced_reset hz,map_smul,hy,smul_eq_mul]
    simp [seed,nextH,hz]
  intro C hc
  have hh := Closed.slot ((hp C hc.1).2.2 rfl) (tailCol (f z) z w)
  exact ⟨fun _ => rfl,hh.nothing,fun _ => hh⟩

theorem early.zero (hd : early f g B i u U l n price h cold) (hb : Tri B) :
    early f g B i u U (l++[0]) n price h cold := by
  have hh := DoneAt.zero hd rfl (seed_good _ _) hb
  intro a ha
  obtain ⟨o,w,Y,P,H,hY,hg,_,hp⟩ := hh a ha
  refine ⟨o,w,Y,P,H,hY,hg,by simp [seed],?_⟩
  exact fun C hc => ⟨fun _ => rfl,(hp C hc).2⟩

theorem early.pair (hd : early f g B i u U l n price h cold)
    (hb : Tri B) (hx : f z = x) (hy : g z = y) {b : R} (h1 : b ≠ 0) :
    early f g B i u U (l++[z,b • z]) (n+1) (price+2-beta)
      (if x = 0 then h+y+b*y else x*y) (nextCold cold x) := by
  intro a ha
  have ha' : a = 0 := by simpa [allowed,seed] using ha
  subst a
  obtain ⟨o,w,Y,P,H,hY,hg,hl,hp⟩ := hd 0 (by simp [allowed,seed])
  have ht (r : R) : signOK r (firstT r) := by
    by_cases hr : r = 0 <;> simp [hr,signOK,firstT]
  have hw : f (b • z) = b*x := by rw [map_smul,hx,smul_eq_mul]
  have H' := (H.push z _ (ht _)).push (b • z) _ (ht _)
  have he : i+(l++[z]).length = i+l.length+1 := by simp [add_assoc]
  simp only [hx,hw,he,List.append_assoc,List.cons_append,List.nil_append] at H'
  refine ⟨_,_,_,_,H',?_,?_,by simp [seed],?_⟩
  · rw [show i+(l++[z,b • z]).length = i+l.length+2 by simp [add_assoc]]
    exact advanced hb (advanced hb hY _ _) _ _
  · intro hn
    by_cases hz : x = 0
    · have he : cold = false := by simpa [nextCold,hz] using hn
      simp [advanceY,hz,firstT,tailCol,hg he,seed,hy]
    have hn' := mul_ne_zero h1 hz
    rw [firstT,ite_eq_right hn',advanced_reset hn']
    simp [seed,hz,hy,mul_mul_mul_comm b x b y,inv3 b h1]
  intro C hc
  have hh := (hp C hc.1.1).2.2 rfl
  refine ⟨fun _ => rfl,?_⟩
  suffices Closed g C i (o++[tailCol x z w,
      tailCol (b*x) (b • z) (advanceY x (firstT x) z w)]) (n+1) (price+2-beta) from
    ⟨this.nothing,fun _ => this⟩
  by_cases hz : x = 0
  · have hh' := (Conflict.Closed.nothing hh).sealPair (by rw [end_far (by simp [Far])]; exact hh)
      (show Same z (b • z) from ⟨b,h1,rfl⟩)
    rw [end_far (by simp [Far])] at hh'
    simp only [hz,mul_zero,tailCol,zero_smul,sub_zero]
    intro s hs; exact (hh'.2.1 s hs).mono (by unfold nz; split <;> norm_num)
  have ht' : tailCol (b*x) (b • z) (advanceY x (firstT x) z w) = 0 := by
    rw [firstT,ite_eq_right hz,advanced_reset hz,tailCol,smul_smul,mul_assoc,inv3 _ hz,
      mul_one,sub_self]
  rw [ht']
  intro s hs
  have he := (Conflict.Closed.nothing (Closed.slot hh (tailCol x z w))).gap s hs
  rw [List.append_assoc,List.singleton_append] at he
  exact he.mono (by norm_num [beta]; linarith)

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
