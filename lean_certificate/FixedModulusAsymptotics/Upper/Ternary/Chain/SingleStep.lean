module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Linear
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


def need (ban : Bool) (q : Q) := ban && q.isNone

theorem DoneAt.mono {p' : ℚ} {cold : Bool} (hd : DoneAt f g B i u U l n price d cold sealed)
    (hp : price ≤ p') : DoneAt f g B i u U l n p' d cold sealed := by
  intro a ha
  obtain ⟨o,w,Y,P,hd,hY,hw,he,hq⟩ := hd _ ha
  refine ⟨o,w,Y,P,hd,hY,hw,he,?_⟩
  intro C hc
  obtain ⟨hl,hh,hc⟩ := hq C hc
  exact ⟨hl,hh.mono hp,fun h s hs => (hc h s hs).mono hp⟩

theorem DoneAt.one (hd : DoneAt f g B i u U l n price d false sealed)
    (hj : i+l.length = j) (h : Good d j) (hb : Tri B) (ban : Bool) (hx : f z = x)
    (hy : g z - x*d.h = y) :
    let A := d.L (B j)
    let r := next d j ban A x y
    DoneAt f g B i u U (l++[z]) (n+1) (price+fee (d.state j) ban A x y) r
      false (need ban r.q) := by
  subst j
  let j := i+l.length
  let s := d.state j
  intro A r a ha
  obtain ⟨he,ht,hv,hw,hu⟩ := scalar_choices d.m d.q.isSome (near j d.q) (d.D 0) A x y a ha
  let b := prior s A x y a
  let t := chooseT s A x y a
  obtain ⟨o,w,Y,P,H,hY,hg,hl,hp⟩ := hd b he
  have hh : g (tailCol (f z) z w) = second s A x y := by
    change y-x*b = second s A x y at hw
    rw [tailCol,hx,map_sub,map_smul,smul_eq_mul,hg rfl,← hw,← hy]; ring
  have ht' : signOK (f z) t := by rw [hx]; exact ⟨ht,hv⟩
  have he' : i+(l++[z]).length = j+1 := by simp [j,add_assoc]
  refine ⟨_,_,_,_,H.push z t ht',?_,?_,?_,?_⟩
  · rw [he']; exact advanced hb hY _ _
  · intro _
    change b+t*second s A x y = x*y + a at hu
    change g (advanceY (f z) t z w) = d.h+x*y+a
    rw [advanceY,map_add,map_smul,smul_eq_mul,hh,hg rfl,add_assoc,hu,add_assoc]
  · rw [hx]; exact next_eval h hb hY ban x y a hl
  intro C hc
  obtain ⟨hc,hc'⟩ := hc
  rw [hx] at hc'
  obtain ⟨hr,ho,_⟩ := hp C hc
  have hm : i+o.length = j := by rw [H.size]
  obtain ⟨h1,h2⟩ := actual_hit ho hm ban A x y hh (by
    intro p hp hg
    exact next_test h x y a hl hr hc' hp (ne_of_eq_of_ne hh.symm hg))
  rw [he']
  refine ⟨next_line h ban x y a hl hr hc',h1,?_⟩
  intro hn
  obtain ⟨hn,hb⟩ := Bool.and_eq_true_iff.mp hn
  apply h2 hn
  by_cases hv : second s A x y = 0
  · exact .inl hv
  right
  change (response j d.q (second s A x y) (hit s ban A x y)).isNone = true at hb
  simpa [response,hv] using hb

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
