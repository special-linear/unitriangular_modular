module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Ticket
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


theorem finish {f g : Read} {i n : ℕ} {d : Data} {u U : Col} {cold sealed : Bool}
    (h : DoneAt f g B i u U l n p d cold sealed) (hs : secured d sealed)
    (ht : beta ≤ q) : Finished f g B i u U l n (p+q) := by
  obtain ⟨a,ha⟩ := allowed_some d.m
  obtain ⟨o,w,Y,P,H,hY,hv,hl,hp⟩ := h a ha
  refine ⟨o,w,Y,P,H,?_⟩
  intro C hc s hr
  obtain ⟨_,ho,hc⟩ := hp C hc
  refine (closedBefore ho hc hs s hr).mono ?_
  rw [end_near]
  unfold ind; split <;> norm_num [beta] at * <;> linarith

theorem done : Claim F G Z B j [] [] 0 false 4 ∧ Initial F G Z B j [] [] 0 := by
  constructor
  · intro i n s d sealed hj h hf hs
    apply Bid.constant
    intro x u U p hp
    simp only [List.append_nil,List.length_nil,add_zero]
    apply finish hp (hs (.inr rfl))
    have hh := (low_credit 4 d.m d.q.isSome (near j d.q) (touch j []) (d.D 0)).1
    change -3/4 ≤ credit 4 (d.state j) (touch j []) at hh
    norm_num [balance,pad,beta,touch]; unfold touch at hh; norm_num at hh; linarith
  intro i n s h hj
  apply Bid.constant
  intro x u U p hp
  simp only [List.append_nil,List.length_nil,add_zero]
  exact finish hp (fun _ => rfl) (by norm_num [balance,pad,beta])

theorem skip (ht : ∀ a ∈ r, j < a) (hb : Tri B) (h : Claim F G Z B (j+1) l r b first k)
    (hi : Initial F G Z B (j+1) l r b) :
    Claim F G Z B j (0::l) r b false k ∧ Initial F G Z B j (0::l) r b := by
  constructor
  · intro i n s d sealed hj hd _ _
    obtain ⟨hg,hf,hs⟩ := through_info hd B
    have he : i+(s++[(0:Col)]).length = j+1 := by simp [← hj,add_assoc]
    have hn : touch j r = false := by
      cases r with
      | nil => simp [touch]
      | cons a r => simp [touch,(ht a (by simp)).ne']
    refine (h he hg (fun _ => hf) (sealed := true) (n := n) (fun _ _ => rfl)).move 0 ?_ ?_
    · have hh := hs.credit_le k (touch (j+1) r)
      rw [unplug_credit] at hh
      rw [hn,zero_add]; exact add_le_add le_rfl hh
    intro a z hz
    rw [zero_add]
    intro u U p hp
    simpa using hz u U p (hp.zero hj hd hb)
  intro i n s t hj
  have he : i+(s++[(0:Col)]).length = j+1 := by simp [← hj,add_assoc]
  refine (hi (n := n) (h := t) he).move 0 (by simp) ?_
  intro a z hz
  rw [zero_add]
  intro u U p hp
  simpa using hz u U p (early.zero hp hb)

theorem any_initial (h : Claim F G Z B j l r b first k)
    (hi : Initial F G Z B j l r b)
    {i n : ℕ} {s : List Col} (hj : i+s.length = j) (t : R) (cold : Bool) :
    Bid F G Z r (balance r b + (if cold then 8 else 1/4))
      (Ticket F G B i s n (seed t) cold true (s++l) (n+r.length)) := by
  cases cold with
  | true => exact hi hj
  | false =>
    refine (h hj (seed_good j t) (fun _ => by simp [Far,seed])
      (sealed := true) (fun _ _ => rfl)).le ?_
    exact add_le_add le_rfl (low_credit _ _ _ _ _ _).2


theorem late_charge : ∀ (k : Depth) (m : Count) (p h : Bool) (D A x y : R),
    let s : State := ⟨m,p,h,D⟩
    fee s true A x y + credit k (change s true A x y) false ≤
      1+fee s false A x y + credit k (change s false A x y) false := by native_decide

theorem single_price (j : ℕ) (k : Depth) (s : State) (A x y : R) (r : List ℕ) (b : ℕ) :
    fee s (decide (r = [])) A x y +
        (balance r b + credit k (change s (decide (r = [])) A x y) (touch (j+1) r)) ≤
      (balance (j::r) b-X) + (fee s false A x y + credit k (change s false A x y) (touch (j+1) r)) := by
  by_cases hr : r = []
  · subst r
    have hh := late_charge k s.m s.pending s.adj s.D A x y
    norm_num [balance,pad,touch]
    linarith
  simp [balance,pad,hr]
  linarith


end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
