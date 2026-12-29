module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Gap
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


def togetherB (B : Columns) (d : Data) (j : ℕ) :=
  let r := stepNo d j 0 1 (d.L (B j))
  stepNo r (j+1) 0 1 (r.L (B (j+1)))

def secured (d : Data) (sealed : Bool) := d.q = none → sealed = true

theorem closedBefore {o : List Col}
    (h : Prefix g C i o n price d.q) (h1 : sealed = true → Closed g C i o n price)
    (hs : secured d sealed) :
    Closed g C i o n (endCost C (i+o.length) d.q price) := by
  by_cases hh : d.q = none
  · rw [hh,endCost]; simpa [adjacent] using h1 (hs hh)
  exact h.reset hh

theorem B_info (B : Columns) (h : Good d j) :
    let r := togetherB B d j
    Good r (j+2) ∧ Far (j+2) r.q ∧ stronger (r.state (j+2)) (forget (d.state j)) := by
  have hh := stepNo_good h 0 1 (d.L (B j))
  exact ⟨stepNo_good hh _ _ _,stepNo_ready hh _ _ _,rfl,rfl,abuts hh.valid,by simp [forget]⟩

theorem DoneAt.Bstep (hd : DoneAt f g B i u U l n price d false sealed)
    (hj : i+l.length = j) (h : Good d j) (hb : Tri B) (hs : secured d sealed)
    (hx : f z = 0) (hy : g z = 0) {w : Col} (hw : Same z w) :
    DoneAt f g B i u U (l++[z,w]) (n+1)
      (price+back (d.state j)-beta) (togetherB B d j) false true := by
  subst j
  let j := i+l.length
  have hwf : f w = 0 := by obtain ⟨a,_,rfl⟩ := hw; simp [hx]
  have hwg : g w = 0 := by obtain ⟨a,_,rfl⟩ := hw; simp [hy]
  intro a ha
  obtain ⟨o,v,Y,P,H,hY,hv,hl,hp⟩ := hd a ha
  have H' := H.push z 1 (by simp [hx,signOK])
  have H'' := H'.push w 1 (by simp [hwf,signOK])
  have he : i+(l++[z]).length = j+1 := by simp [j,add_assoc]
  have he' : i+(l++[z,w]).length = j+2 := by simp [j,add_assoc]
  simp only [hx,hwf,he,List.append_assoc,List.cons_append,List.nil_append] at H''
  let Y' := advanceY 0 1 (B j) Y
  have ht := advanced hb hY 0 1
  obtain ⟨hd1,hk1⟩ := stepNo_mark h hb hY 0 1 a hl (.inl rfl)
  let r := stepNo d j 0 1 (d.L (B j))
  have hr : Good r (j+1) := stepNo_good h _ _ _
  obtain ⟨hd2,hk2⟩ := stepNo_mark hr hb ht 0 1 a hd1 (.inl rfl)
  refine ⟨_,_,_,_,H'',?_,?_,hd2,?_⟩
  · rw [he']; exact advanced hb ht _ _
  · intro _
    simp [advanceY,tailCol,hv rfl,hy,hwg,togetherB,stepNo]
  intro C hc
  obtain ⟨⟨hc,hc1⟩,hc2⟩ := hc
  obtain ⟨hr,ho,hc⟩ := hp C hc
  rw [he']
  refine ⟨hk2 C (hk1 C hr hc1) hc2,?_⟩
  have hh := ho.sealPair (closedBefore ho hc hs) hw
  rw [H.size,back_end] at hh
  simp only [tailCol,zero_smul,sub_zero]
  simp only [hy,nz,ite_true,Nat.cast_zero,add_zero] at hh
  exact ⟨hh.1,fun _ => hh.2.1⟩

def marked (h : R) : Data := ⟨none,2,h,fun _ => 0,0⟩

theorem marked_good (j : ℕ) (h : R) : Good (marked h) j := by
  constructor <;> simp [marked,Valid,Stripped,Data.state,State.ok,near]

theorem twoSigns : ∀ a b t : R, a ≠ 0 → b ≠ 0 →
    ∃ r s : R, r ≠ 0 ∧ s ≠ 0 ∧ r*a+s*b=t := by decide

theorem allowed_some (m : Count) : ∃ t : R, allowed m t := by revert m; decide


theorem DoneAt.Zstep (hd : DoneAt f g B i u U l n price d false sealed)
    (hj : i+l.length = j) (hb : Tri B) (hs : secured d sealed)
    (hx : f z = 0) (hy : g z ≠ 0) {w : Col} (hw : Same z w) :
    DoneAt f g B i u U (l++[z,w]) (n+1)
      (price+(back (d.state j)+1)-beta) (marked d.h) false true := by
  subst j
  let j := i+l.length
  have hwf : f w = 0 := by obtain ⟨a,_,rfl⟩ := hw; simp [hx]
  have hwg : g w ≠ 0 := by obtain ⟨a,ha,rfl⟩ := hw; simp [hy,ha]
  intro a _
  obtain ⟨b,hb'⟩ := allowed_some d.m
  obtain ⟨o,v,Y,P,H,hY,hv,hl,hp⟩ := hd b hb'
  obtain ⟨r,s,hr,hs',heq⟩ := twoSigns _ _ (a-b) hy hwg
  have H' := H.push z r (by simp [hx,signOK,hr])
  have H'' := H'.push w s (by simp [hwf,signOK,hs'])
  have he : i+(l++[z]).length = j+1 := by simp [j,add_assoc]
  have he' : i+(l++[z,w]).length = j+2 := by simp [j,add_assoc]
  simp only [hx,hwf,he,List.append_assoc,List.cons_append,List.nil_append] at H''
  refine ⟨_,_,_,_,H'',?_,?_,by simp [marked],?_⟩
  · rw [he']; exact advanced hb (advanced hb hY _ _) _ _
  · intro _
    simp [advanceY,tailCol,hv rfl,marked]
    linear_combination heq
  intro C hc
  obtain ⟨⟨hc,_⟩,_⟩ := hc
  obtain ⟨_,ho,hc⟩ := hp C hc
  have hh := ho.sealPair (closedBefore ho hc hs) hw
  rw [H.size,back_end] at hh
  simp only [tailCol,zero_smul,sub_zero]
  simp only [hy,nz,ite_false,Nat.cast_one,add_assoc] at hh
  exact ⟨fun _ => rfl,hh.1,fun _ => hh.2.1⟩


end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
