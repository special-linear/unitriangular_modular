module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.After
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


def response (j : ℕ) (q : Q) (w : R) (hit : Bool) : Q :=
  if hw : w = 0 then q else if hit then none else some ⟨j,w,hw,[]⟩

theorem response_info (h : Good d j) (w : R) (t : Bool) :
    let q := response j d.q w t
    Valid q (j+1) ∧ Stripped q ∧
    q.isSome = (if w = 0 then d.q.isSome else !t) ∧
    near (j+1) q = (if w = 0 then false else !t) := by
  by_cases hw : w = 0
  · simpa only [response,hw,dite_true,ite_true,abuts h.valid,eq_self, and_true]
      using And.intro (h.valid.after (Nat.lt_succ_self _)).1 h.simple
  cases t <;> simp [response,hw,Valid,near,Stripped]

theorem back_end (d : Data) (j : ℕ) (C : Columns) (p : ℚ) :
    endCost C j d.q p = p+back (d.state j) := by
  rw [end_near]
  cases he : near j d.q <;> simp [ind,back,Data.state,he]

theorem actual_hit (hp : Prefix g C i l n price d.q)
    (hj : i+l.length = j)
    (ban : Bool) (A x y : R) (hz : g z = second (d.state j) A x y)
    (hc : ∀ p, d.q = some p → g z ≠ 0 →
      p.r * form C p.loc j (C j) = coeff (d.state j) A x y) :
    let s := d.state j
    let r := price+fee s ban A x y
    Prefix g C i (l++[z]) (n+1) r (response j d.q (second s A x y) (hit s ban A x y)) ∧
    (ban = true → (second s A x y = 0 ∨ hit s ban A x y = true) →
      Closed g C i (l++[z]) (n+1) r) := by
  subst j
  let j := i+l.length
  let s := d.state j
  by_cases he : second s A x y = 0
  · have h0 := hz.trans he
    have hh := hp.invisible h0
    have hh' := hp.hide h0
    rw [back_end] at hh hh'
    simp only [fee,response,show second (d.state (i+l.length)) A x y = 0 from he,
      ite_true,dite_true]
    exact ⟨hh,fun _ _ => hh'⟩
  have hn := ne_of_eq_of_ne hz he
  change Prefix _ _ _ _ _ (price + fee s ban A x y)
    (response j d.q (second s A x y) (hit s ban A x y)) ∧ _
  by_cases ht : hit s ban A x y = true
  · have hh : ∃ p, d.q = some p := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ht).1
    obtain ⟨p,hp'⟩ := hh
    have hd := (Bool.and_eq_true_iff.mp ht).2
    change (near j d.q || _) = true at hd
    rw [hp'] at hd hp
    have he' : (graph C).keep p j (g z) = false := by
      by_cases ha : p.loc+1 = j
      · simp [Graph.keep,Graph.clear,graph,ha]
      have h1 : g z + p.r * form C p.loc j (C j) ≠ 0 := by
        rw [hc p hp' hn,hz]
        simpa [near,ha] using (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp hd).resolve_left
          (by simp [near,ha]))).2
      simp [Graph.keep,graph,h1]
    constructor
    · simp only [fee,response,he,ht,dite_false,ite_false,ite_true]
      exact hp.hit hn he'
    intro hb _
    have ha : p.loc+1 = j := by simpa [hb,near] using hd
    change Closed _ _ _ _ _ (price + fee s ban A x y)
    simp only [fee,he,ht,ite_false,ite_true]
    exact (hp.near p rfl ha).pair hn
  have hf : Far j d.q := by
    intro p hp he
    apply ht
    simp [hit,s,Data.state,hp,near,he]
  refine ⟨?_,fun _ h => (h.elim he ht).elim⟩
  simp only [fee,response,he,ht,dite_false,ite_false]
  simpa [hz,j,s] using hp.unmatched hf hn

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
