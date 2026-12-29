module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.SingleStep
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


def stepNo (d : Data) (j : ℕ) (x t A : R) : Data :=
  ⟨d.q,d.m,d.h,fun a => d.D a - t*(A-x*d.D 0),
    if d.q.isSome then extend d.L j (A-x*d.D 0) else 0⟩

theorem stepNo_good (h : Good d j) (x t A : R) :
    Good (stepNo d j x t A) (j+1) := by
  refine ⟨(h.valid.after (Nat.lt_succ_self _)).1,h.simple,?_,?_⟩
  · intro hm hq a ha
    simp only [stepNo,h.affine hm hq _ ha]; ring
  simp [State.ok,stepNo,Data.state,abuts h.valid]

theorem stepNo_ready (h : Good d j) (t A : R) (x : R) :
    Far (j+1) (stepNo d j x t A).q :=
  (h.valid.after (Nat.lt_succ_self _)).2

theorem stepNo_mark (h : Good d j) (hb : Tri B) {Y : Col} (hY : Above Y j) (x t a : R)
    (hd : d.q ≠ none → d.L Y = d.D a) (hx : x = 0 ∨ a = 0) :
    let r := stepNo d j x t (d.L (B j))
    (r.q ≠ none → r.L (advanceY x t (B j) Y) = r.D a) ∧
    ∀ C, (∀ W, line d.q C j W = d.L W) → C j = tailCol x (B j) Y →
      ∀ W, line r.q C (j+1) W = r.L W := by
  let A := d.L (B j)
  have he (hn : d.q ≠ none) : d.L (tailCol x (B j) Y) = A-x*d.D 0 := by
    rw [tailCol,map_sub,map_smul,smul_eq_mul,hd hn]
    rcases hx with rfl|rfl <;> simp [A]
  constructor
  · intro hn
    simp only [stepNo,ite_eq_left (Option.isSome_iff_ne_none.mpr (show d.q ≠ none from hn))]
    rw [← he hn,extend_eval _ _ _ _ _ _ (hY _ le_rfl) (hb.diag _),hd hn,he hn]
  intro C hC hc W
  by_cases hn : d.q = none
  · simp [stepNo,hn,line]
  simp only [stepNo,ite_eq_left (Option.isSome_iff_ne_none.mpr hn)]
  exact line_extend d h.valid hC _ (fun h => hc ▸ he h) W hn

theorem DoneAt.gap {cold : Bool} (hd : DoneAt f g B i u U l n price d cold sealed)
    (hj : i+l.length = j) (h : Good d j) (hb : Tri B) (t : R)
    (hz : f z = x) (ht : signOK x t) (hx : x = 0 ∨ d.m = 0)
    (he : ∀ o w Y P, Direct f B i u U l o w Y P → tailCol x z w = 0) :
    DoneAt f g B i u U (l++[z]) n price (stepNo d j x t (d.L (B j))) cold true := by
  subst j
  let j := i+l.length
  intro a ha
  obtain ⟨o,w,Y,P,H,hY,hg,hl,hp⟩ := hd a ha
  have he' : i+(l++[z]).length = j+1 := by simp [j,add_assoc]
  have hw : tailCol (f z) z w = 0 := by rw [hz]; exact he _ _ _ _ H
  have hh : x = 0 ∨ a = 0 := hx.imp_right (fun h => by
    change allowed d.m a at ha
    simpa [allowed,h] using ha)
  obtain ⟨hm,hk⟩ := stepNo_mark h hb hY x t a hl hh
  refine ⟨_,_,_,_,H.push z t (by rwa [hz]),?_,?_,?_,?_⟩
  · rw [he']; exact advanced hb hY _ _
  · intro hc
    rw [advanceY,hw,smul_zero,add_zero,hg hc]; rfl
  · rw [hz]; exact hm
  intro C hc
  obtain ⟨hc,hc'⟩ := hc
  obtain ⟨hr,ho,_⟩ := hp C hc
  rw [hz] at hc'
  rw [he',hw]
  exact ⟨hk C hr hc',ho.blank,fun _ => ho.gap⟩

theorem Direct.last {o : List Col} {w Y : Col} {P : Columns → Prop}
    (h : Direct f B i u U (l++[z]) o w Y P) (hz : f z ≠ 0) : w = f z • z := by
  generalize he : l++[z] = l' at h
  cases h with
  | start => simp at he
  | @push l' _ _ _ _ h z' t ht =>
    have hh := congrArg List.getLast? he
    simp at hh
    subst z'
    rw [ht.2 hz,advanced_reset hz]


def unplug (s : State) : State := ⟨s.m,s.pending,false,s.D⟩

def through (d : Data) (j : ℕ) (B : Columns) :=
  stepNo d j 0 (if d.D 0 = d.L (B j) then (-1:R) else 1) (d.L (B j))

theorem unplug_credit (k : Depth) (s : State) (b : Bool) :
    credit k (unplug s) b = credit k s false := by simp [unplug,credit,State.index]; rfl

theorem through_info (h : Good d j) (B : Columns) :
    Good (through d j B) (j+1) ∧ Far (j+1) (through d j B).q ∧
    stronger ((through d j B).state (j+1)) (unplug (d.state j)) := by
  refine ⟨stepNo_good h _ _ _,stepNo_ready h _ _ _,rfl,rfl,abuts h.valid,?_⟩
  intro _ _ he
  simpa [through,Data.state,stepNo] using keep_D (d.D 0) (d.L (B j)) he

theorem DoneAt.zero {cold : Bool} (hd : DoneAt f g B i u U l n price d cold sealed)
    (hj : i+l.length = j) (h : Good d j) (hb : Tri B) :
    DoneAt f g B i u U (l++[0]) n price (through d j B) cold true := by
  apply hd.gap hj h hb _ (map_zero f) _ (.inl rfl)
  · intros; simp [tailCol]
  simp [signOK]; split <;> decide

theorem DoneAt.doubleA (hd : DoneAt f g B i u U (l++[z]) n price d false sealed)
    (hj : i+l.length = j) (h : Good d (j+1)) (hb : Tri B) (hm : d.m = 0)
    (hz : f z ≠ 0) {w : Col} (hw : Same z w) :
    DoneAt f g B i u U (l++[z,w]) n price
      (stepNo d (j+1) (f w) (f w) (d.L (B (j+1)))) false true := by
  have he : f w ≠ 0 := by
    obtain ⟨a,ha,rfl⟩ := hw; rw [map_smul,smul_eq_mul]; exact mul_ne_zero ha hz
  rw [show l++[z,w] = (l++[z])++[w] by simp]
  apply hd.gap (by simp [← hj,add_assoc]) h hb _ rfl ⟨he,fun _ => rfl⟩ (.inr hm)
  intro o u' Y P hh
  obtain ⟨a,ha,rfl⟩ := hw
  rw [tailCol,hh.last hz,map_smul,smul_eq_mul,smul_smul,mul_assoc,inv3 _ hz,mul_one,sub_self]


end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
