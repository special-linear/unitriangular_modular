module

public import FixedModulusAsymptotics.Upper.Ternary.Game.GameStart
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

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {F G : Ω → Read} {Z : Columns}
  {j : ℕ} {r : List ℕ} {p q : ℚ} {P Q : Ω → ℚ → Prop}

variable {B : Columns} {l : List Col} {b : ℕ} {k : Depth} {first : Bool}


theorem warmup (h : iid F G Z (j::r)) (hj : j ∉ r)
    (hp : ∀ x y, Bid F G Z r (balance r b + (if x = (0:R) then 8 else 1/4) + 3)
      (fun a z => F a (Z j) = x → G a (Z j) = y → P a z)) :
    Bid F G Z (j::r) (balance r b + 8) P := by
  refine (Bid.draw h hj (fun x _ => balance r b + (if x = 0 then 8 else 1/4) + 3) hp).le ?_
  have h1 : (1:R) ≠ 0 := by decide
  have h2 : (-1:R) ≠ 0 := by decide
  norm_num [draw9,mean3,h1,h2]
  linarith

theorem single_step (hf : iid F G Z (j::r)) (hj : j ∉ r) (hb : Tri B)
    (h : Claim F G Z B (j+1) l r b false k) (hi : Initial F G Z B (j+1) l r b) :
    Claim F G Z B j (Z j::l) (j::r) b false (bump k) ∧
    Initial F G Z B j (Z j::l) (j::r) b := by
  constructor
  · intro i n s d sealed he hd _ _
    let A := d.L (B j)
    let w := d.state j
    let ban := decide (r = [])
    let t := touch (j+1) r
    let value := fun x y => (balance (j::r) b-X) +
      (fee w false A x y+credit k (change w false A x y) t)
    have hcap : draw9 value ≤ balance (j::r) b + credit (bump k) w (touch j (j::r)) := by
      have hh : stepS k w A t ≤ X + credit (bump k) w true :=
        averageS k _ _ _ _ A t hd.ok
      unfold value; rw [draw9_add,show touch j (j::r) = true by simp [touch]]
      unfold stepS at hh; linarith
    refine Bid.le (Bid.center hf hj d.h value ?_) hcap
    intro x y
    let d' := next d j ban A x y
    obtain ⟨hg,hs⟩ := next_good hd ban A x y
    have hu : i+(s++[Z j]).length = j+1 := by simp [← he,add_assoc]
    have hn : false = true ∨ r = [] → secured d' (need ban d'.q) := by
      intro hr
      have hv : r = [] := by simpa using hr
      rw [show ban = true by simp [ban,hv]]
      exact secured_need _ rfl
    refine (h (n := n+1) hu hg (by simp) hn).move (fee w ban A x y) ?_ ?_
    · exact le_trans (add_le_add le_rfl (add_le_add le_rfl (hs.credit_le k t)))
        (single_price j k w A x y r b)
    intro a z hz hx hy u U p hp
    rw [← add_assoc]
    simpa [add_assoc,add_comm,add_left_comm] using hz u U _ (hp.one he hd hb ban hx hy)
  intro i n s t he
  refine Bid.le (warmup (b := b) hf hj ?_) ?_
  · intro x y
    have hu : i+(s++[Z j]).length = j+1 := by simp [← he,add_assoc]
    refine (any_initial h hi (n := n+1) hu (nextH t x y) (nextCold true x)).move 1 ?_ ?_
    · by_cases hx : x = 0 <;> simp [hx,nextCold] <;> linarith
    intro a z hz hx hy u U p hp
    rw [← add_assoc]
    simpa [add_assoc,add_comm,add_left_comm] using hz u U _ (early.one hp hb hx hy)
  unfold balance pad
  simp only [List.length_cons,Nat.cast_succ,reduceCtorEq,ite_false]
  split <;> norm_num [X]; linarith

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
