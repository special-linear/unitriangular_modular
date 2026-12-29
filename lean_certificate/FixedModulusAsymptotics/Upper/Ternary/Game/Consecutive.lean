module

public import FixedModulusAsymptotics.Upper.Ternary.Game.GamePair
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


def follow (k : Depth) (B : Columns) (d : Data) (j : ℕ) (x y r z : R) :=
  let s := d.state j
  let A := d.L (B j)
  let d₁ := next d j false A x y
  let d₂ := next d j true A x y
  if r = 0 then
    if z = 0 then fee s true A x y + Dvalue k d₂ (j+1) (d₂.L (B (j+1))) 0 0
    else feeZ s A (d.L (B (j+1))) x y z + credit k clear false
  else fee s false A x y + Dvalue k d₁ (j+1) (d₁.L (B (j+1))) r (z-r*d₁.h)

def chargeSD (k : Depth) (s : State) (A C x y : R) :=
  let z := change s true A x y
  (6*(fee s false A x y + directA k (change s false A x y)) +
    (fee s true A x y + back z + credit k (forget z) false) +
    2*(half (feeZ s A C x y) + credit k clear false))/9

theorem follow_price (k : Depth) (B : Columns) (hd : Good d j) (x y : R) :
    draw9 (follow k B d j x y) ≤
      chargeSD k (d.state j) (d.L (B j)) (d.L (B (j+1))) x y := by
  let s := d.state j
  let A := d.L (B j)
  let K := d.L (B (j+1))
  let d₁ := next d j false A x y
  let d₂ := next d j true A x y
  let t := d₁.state (j+1)
  let z := change s true A x y
  let A' := d₁.L (B (j+1))
  obtain ⟨hg,hs⟩ := next_good hd false A x y
  have ha : priceA k t A' ≤ directA k (change s false A x y) :=
    (averageA k _ _ _ _ A' hg.ok).trans (hs.direct_le k)
  have he (r : R) (hr : r ≠ 0) : mean3 (follow k B d j x y r) =
      fee s false A x y + mean3 (Dvalue k d₁ (j+1) A' r) := by
    have hu : follow k B d j x y r =
        fun z => fee s false A x y + Dvalue k d₁ (j+1) A' r (z-r*d₁.h) := by
      funext a; simp [follow,hr,s,d₁,A',A]
    rw [hu,show mean3 (fun b => fee s false A x y + Dvalue k d₁ (j+1) A' r (b-r*d₁.h)) =
        fee s false A x y + mean3 (fun b => Dvalue k d₁ (j+1) A' r (b-r*d₁.h)) by unfold mean3; ring,
        mean_shift]
  have hb : follow k B d j x y 0 0 =
      fee s true A x y + back z + credit k (forget z) false := by
    have hh : stronger (d₂.state (j+1)) z := (next_good hd true A x y).2
    have hv : back (d₂.state (j+1)) = back z := by rw [back,back,hh.2.2.1]
    simp only [follow,ite_true,Dvalue,feeD,changeD,add_zero]
    change fee s true A x y + (back (d₂.state (j+1)) + credit k (forget (d₂.state (j+1))) false) = _
    rw [hv,hh.forget_eq,add_assoc]
  have hz : half (follow k B d j x y 0) =
      half (feeZ s A K x y) + credit k clear false := by
    simp [half,follow,show (1:R) ≠ 0 by decide,show (-1:R) ≠ 0 by decide,s,A,K]
    ring
  rw [draw9_split,hb,hz,half,he _ (by decide),he _ (by decide)]
  change _ ≤ chargeSD k s A K x y
  unfold chargeSD
  change half (fun u => mean3 (Dvalue k d₁ (j+1) A' u)) ≤ _ at ha
  unfold half at ha
  unfold z
  linarith


theorem SD_move (hb : Tri B) (h : Claim F G Z B (j+3) l r b first k)
    (he : i+s.length = j) (hd : Good d j) (hv : v ≠ 0) (x y r' z : R) :
    Bid F G Z r (balance r b - beta + follow k B d j x y r' z)
      (fun a w => F a (Z (j+1)) = r' → G a (Z (j+1)) = z →
        F a (Z j) = x → G a (Z j) - x*d.h = y →
        Ticket F G B i s n d false sealed (s++Z j::Z (j+1)::(v • Z (j+1))::l)
          (n+2+r.length) a w) := by
  let A := d.L (B j)
  let K := d.L (B (j+1))
  let t := d.state j
  have hh : i+(s++[Z j]).length = j+1 := by simp [← he,add_assoc]
  by_cases hr : r' = 0
  · subst r'
    by_cases hz : z = 0
    · subst z
      let d' := next d j true A x y
      have hg := (next_good hd true A x y).1
      refine (D_move hb h (n := n+1) (sealed := need true d'.q) hh hg hv 0 0
        (fun _ => secured_need _ rfl)).move (fee t true A x y) ?_ ?_
      · simp only [follow,ite_true,t,A]; linarith
      intro a w hw hr hz hx hy u U p hp
      have hu := hw hr (by rw [hz,zero_mul,sub_zero]) u U _ (hp.one he hd hb true hx hy)
      rw [← add_assoc]
      simpa using hu
    have hu : i+(s++[Z j,Z (j+1),v • Z (j+1)]).length = j+3 := by simp [← he,add_assoc]
    refine (h (n := n+2) (sealed := true) hu (marked_good _ 0) (by simp [Far,marked])
      (fun _ _ => rfl)).move (feeZ t A K x y z-beta) ?_ ?_
    · have hq : credit k ((marked 0).state (j+3)) (touch (j+3) r) = credit k clear false := by
        simp [marked,Data.state,credit,State.index,near,clear]
      simp only [follow,hz,ite_true,ite_false,hq,t,A,K]; linarith
    intro a w hw hr hz' hx hy u U p hp
    rw [← add_assoc,← add_sub_assoc]
    simpa using hw u U _ (hp.SZ he hd hb hx hy hr hz' hz ⟨v,hv,rfl⟩)
  let d' := next d j false A x y
  have hg := (next_good hd false A x y).1
  refine (D_move hb h (n := n+1) (sealed := need false d'.q) hh hg hv r' (z-r'*d'.h)
    (by simp [hr])).move (fee t false A x y) ?_ ?_
  · simp only [follow,hr,ite_false,t,d',A]; linarith
  intro a w hw hr hz hx hy u U p hp
  have hu := hw hr (by rw [hz]) u U _ (hp.one he hd hb false hx hy)
  rw [← add_assoc]
  simpa using hu


end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
