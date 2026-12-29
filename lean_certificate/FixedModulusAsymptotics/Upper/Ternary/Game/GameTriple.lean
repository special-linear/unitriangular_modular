module

public import FixedModulusAsymptotics.Upper.Ternary.Game.Consecutive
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

variable {i n : ℕ} {s : List Col} {d : Data} {sealed : Bool} {v : R}


theorem SD_balance (r : List ℕ) (j : ℕ) (b : ℕ) :
    balance r b - beta + (2*X+Y) ≤ balance (j::(j+1)::r) (b+1) := by
  simp [balance,pad]
  split <;> linarith

theorem triple_step (hf : iid F G Z (j::(j+1)::r)) (hj : j ∉ (j+1)::r) (hk : j+1 ∉ r)
    (hb : Tri B) (h : Claim F G Z B (j+3) l r b first k)
    (hi : Initial F G Z B (j+3) l r b) (hv : v ≠ 0) :
    Claim F G Z B j (Z j::Z (j+1)::(v • Z (j+1))::l) (j::(j+1)::r) (b+1) false 1 ∧
    Initial F G Z B j (Z j::Z (j+1)::(v • Z (j+1))::l) (j::(j+1)::r) (b+1) := by
  constructor
  · intro i n s d sealed he hd _ _
    let A := d.L (B j)
    let K := d.L (B (j+1))
    have ha : stepSD k (d.state j) A K ≤ 2*X+Y+credit 1 (d.state j) true :=
      averageSD k _ _ _ _ A K hd.ok
    refine Bid.le (Bid.center hf hj d.h
      (fun x y => balance r b-beta + chargeSD k (d.state j) A K x y) ?_) ?_
    · intro x y
      refine Bid.le (Bid.draw hf.tail hk
        (fun a z => balance r b-beta+follow k B d j x y a z) ?_) ?_
      · intro a z
        simpa only [List.length_cons,show n + (r.length+1+1) = n+2+r.length by omega] using
          SD_move hb h (n := n) (sealed := sealed) he hd hv x y a z
      rw [draw9_add]; exact add_le_add le_rfl (follow_price k B hd x y)
    rw [draw9_add,show touch j (j::(j+1)::r) = true by simp [touch]]
    change balance r b-beta + stepSD k (d.state j) A K ≤ _
    linarith [SD_balance r j b]
  intro i n s t he
  refine Bid.le (warmup (b := b) hf hj ?_) ?_
  · intro x y
    have hu : i+(s++[Z j,Z (j+1),v • Z (j+1)]).length = j+3 := by simp [← he,add_assoc]
    refine Bid.le (Bid.draw hf.tail hk
      (fun _ _ => balance ((j+1)::r) b + (if x=0 then 8 else 1/4) + 3) ?_) ?_
    · intro a z
      let q := nextH t x y
      let q' := if a=0 then q+z+v*z else a*z
      refine (any_initial h hi (n := n+2) hu q' (nextCold (nextCold true x) a)).move
        (1+(2-beta)) ?_ ?_
      · have ht : balance r b ≤ balance ((j+1)::r) b := by
          unfold balance pad
          simp only [List.length_cons,Nat.cast_succ,reduceCtorEq,ite_false]
          split <;> norm_num [X]; linarith
        by_cases hx : x = 0 <;> by_cases hy : a = 0 <;>
          simp [hx,hy,nextCold,beta] <;> linarith
      intro c w hw ha hz hx hy u U p hp
      have hh := early.pair (early.one hp hb hx hy) hb ha hz hv
      have ht := hw u U (p+1+2-beta) (by simpa only [List.append_assoc,List.singleton_append,early,q',q] using hh)
      rw [show p + (1+(2-beta)+w) = p+1+2-beta+w by ring]
      simpa [add_assoc,add_comm,add_left_comm,show 2=1+1 by rfl] using ht
    · unfold draw9 mean3; linarith
  have := D_balance ((j+1)::r) j b
  norm_num [X,Y,beta] at this; linarith

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
