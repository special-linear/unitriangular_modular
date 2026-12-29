module

public import FixedModulusAsymptotics.Upper.Ternary.Game.GameOne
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


def Dvalue (k : Depth) (d : Data) (j : ℕ) (A x y : R) :=
  feeD (d.state j) A x y + credit k (changeD (d.state j) A x y) false

theorem D_move (hb : Tri B) (h : Claim F G Z B (j+2) l r b first k)
    (he : i+s.length = j) (hd : Good d j) (hv : v ≠ 0) (x y : R)
    (hs : x = 0 → secured d sealed) :
    Bid F G Z r (balance r b - beta + Dvalue k d j (d.L (B j)) x y)
      (fun a z => F a (Z j) = x → G a (Z j) - x*d.h = y →
        Ticket F G B i s n d false sealed (s++Z j::(v • Z j)::l) (n+1+r.length) a z) := by
  let A := d.L (B j)
  obtain ⟨hg,hf,hs'⟩ := D_info B hd x y v
  have hh : i+(s++[Z j,v • Z j]).length = j+2 := by simp [← he,add_assoc]
  refine (h (n := n+1) (sealed := true) hh hg (fun _ => hf) (fun _ _ => rfl)).move
    (feeD (d.state j) A x y-beta) ?_ ?_
  · have hu := hs'.credit_le k (touch (j+2) r)
    have he (a : R) : (changeD (d.state j) A x y).adj = false := by
      unfold changeD; split_ifs <;> rfl
    have hc : credit k (changeD (d.state j) A x y) (touch (j+2) r) =
        credit k (changeD (d.state j) A x y) false := by
      simp [credit,State.index,he 0]
    change credit k _ _ ≤ credit k (changeD (d.state j) A x y) _ at hu
    rw [hc] at hu
    unfold Dvalue; unfold A at *; linarith
  intro a z hz hx hy u U p hp
  rw [← add_assoc,← add_sub_assoc]
  simpa using hz u U _ (hp.pair he hd hb hs hx hy hv)

theorem D_balance (r : List ℕ) (j : ℕ) (b : ℕ) :
    balance r b - beta + (X+Y) ≤ balance (j::r) (b+1) := by
  simp [balance,pad]
  split <;> linarith

theorem pair_step (hf : iid F G Z (j::r)) (hj : j ∉ r) (hb : Tri B)
    (h : Claim F G Z B (j+2) l r b first k) (hi : Initial F G Z B (j+2) l r b)
    (hv : v ≠ 0) :
    Claim F G Z B j (Z j::(v • Z j)::l) (j::r) (b+1) true 0 ∧
    Initial F G Z B j (Z j::(v • Z j)::l) (j::r) (b+1) := by
  constructor
  · intro i n s d sealed he hd ht hs
    let A := d.L (B j)
    have he' : (d.state j).adj = false := by
      unfold Data.state
      have hh := ht rfl
      cases hq : d.q with
      | none => rfl
      | some p => simp [near,hh p hq]
    have hl : stepD k (d.state j) A ≤ X + Y + credit 0 (d.state j) true := by
      have hu := averageD k d.m d.q.isSome (d.D 0) A
      change near j d.q = false at he'
      simpa only [Data.state,he'] using hu
    refine Bid.le (Bid.center hf hj d.h (fun x y => balance r b-beta + Dvalue k d j A x y)
      (fun x y => ?_)) ?_
    · simpa only [List.length_cons,show n + (r.length+1) = n+1+r.length by omega] using
        D_move hb h (n := n) he hd hv x y (fun _ => hs (.inl rfl))
    rw [draw9_add,show touch j (j::r) = true by simp [touch]]
    change balance r b-beta + stepD k (d.state j) A ≤ _
    linarith [D_balance r j b]
  intro i n s t he
  refine Bid.le (warmup (b := b) hf hj ?_) ?_
  · intro x y
    have hu : i+(s++[Z j,v • Z j]).length = j+2 := by simp [← he,add_assoc]
    refine (any_initial h hi (n := n+1) hu (if x=0 then t+y+v*y else x*y)
      (nextCold true x)).move (2-beta) ?_ ?_
    · by_cases hx : x = 0 <;> simp [hx,nextCold,beta] <;> linarith
    intro a z hz hx hy u U p hp
    rw [← add_assoc,← add_sub_assoc]
    simpa [add_assoc,add_comm,add_left_comm] using hz u U _ (early.pair hp hb hx hy hv)
  have := D_balance r j b
  norm_num [X,Y,beta] at this; linarith

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
