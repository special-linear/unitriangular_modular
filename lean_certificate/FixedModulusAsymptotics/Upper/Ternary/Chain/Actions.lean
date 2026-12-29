module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.BlankPair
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


def actionD (B : Columns) (d : Data) (j : ℕ) (x y b : R) :=
  if x = 0 then if y = 0 then togetherB B d j else marked d.h
  else
    let r := next d j false (d.L (B j)) x y
    stepNo r (j+1) (b*x) (b*x) (r.L (B (j+1)))

theorem D_info (B : Columns) (h : Good d j) (x y b : R) :
    let r := actionD B d j x y b
    Good r (j+2) ∧ Far (j+2) r.q ∧ stronger (r.state (j+2)) (changeD (d.state j) (d.L (B j)) x y) := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simpa only [actionD,changeD,hx,hy,ite_true] using B_info B h
    simp only [actionD,changeD,hx,hy,ite_true,ite_false]
    exact ⟨marked_good _ _,by simp [Far,marked],rfl,rfl,rfl,by simp [clear]⟩
  simp only [actionD,changeD,hx,ite_false]
  obtain ⟨hh,he⟩ := next_good h false (d.L (B j)) x y
  rw [← he.forget_eq]
  exact ⟨stepNo_good hh _ _ _,stepNo_ready hh _ _ _,rfl,rfl,abuts hh.valid,by simp [forget]⟩

theorem DoneAt.pair (hd : DoneAt f g B i u U l n price d false sealed)
    (hj : i+l.length = j) (h : Good d j) (hb : Tri B) (hs : x = 0 → secured d sealed)
    (hx : f z = x) (hy : g z - x*d.h = y) {b : R} (h1 : b ≠ 0) :
    DoneAt f g B i u U (l++[z,b • z]) (n+1)
      (price+feeD (d.state j) (d.L (B j)) x y-beta) (actionD B d j x y b) false true := by
  by_cases he : x = 0
  · have hg : g z = y := by simpa [he] using hy
    by_cases hz : y = 0
    · simpa only [actionD,feeD,he,hz,ite_true,add_zero] using
        hd.Bstep hj h hb (hs he) (hx.trans he) (hg.trans hz) ⟨b,h1,rfl⟩
    simpa only [actionD,feeD,he,hz,ite_true,ite_false] using
      hd.Zstep hj hb (hs he) (hx.trans he) (ne_of_eq_of_ne hg hz) ⟨b,h1,rfl⟩
  obtain ⟨hh,_⟩ := next_good h false (d.L (B j)) x y
  have he' := (hd.one hj h hb false hx hy).doubleA hj hh hb
    (by simp [next,resets,he]) (ne_of_eq_of_ne hx he) ⟨b,h1,rfl⟩
  simpa only [actionD,feeD,he,ite_false,add_comm beta,← add_assoc,add_sub_cancel_right,
    map_smul,smul_eq_mul,hx] using he'

theorem secured_need (q : Q) (h : d.q = q) : secured d (need true q) := by
  intro hn; simp [need,← h,hn]

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
