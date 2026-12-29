module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Bids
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


def Finished (f g : Read) (B : Columns) (i : ℕ) (u U : Col) (l : List Col) (n : ℕ) (c : ℚ) :=
  ∃ o w Y P, Direct f B i u U l o w Y P ∧ ∀ C, P C → Closed g C i o n c

def Ticket (F G : Ω → Read) (B : Columns) (i : ℕ) (s : List Col) (n : ℕ)
    (d : Data) (cold sealed : Bool) (out : List Col) (m : ℕ) (a : Ω) (z : ℚ) :=
  ∀ u U price, DoneAt (F a) (G a) B i u U s n price d cold sealed →
    Finished (F a) (G a) B i u U out m (price+z)

def pad (r : List ℕ) : ℚ := if r = [] then 1 else 2
def touch (j : ℕ) (r : List ℕ) := decide (r.head? = some j)
def balance (r : List ℕ) (b : ℕ) := X*r.length + (Y-beta)*b + pad r

def Claim (F G : Ω → Read) (Z B : Columns) (j : ℕ) (l : List Col) (r : List ℕ)
    (b : ℕ) (firstD : Bool) (k : Depth) :=
  ∀ {i n : ℕ} {s : List Col} {d : Data} {sealed : Bool},
    i+s.length = j → Good d j → (firstD = true → Far j d.q) →
    (firstD = true ∨ r = [] → secured d sealed) →
    Bid F G Z r (balance r b + credit k (d.state j) (touch j r))
      (Ticket F G B i s n d false sealed (s++l) (n+r.length))

def Initial (F G : Ω → Read) (Z B : Columns) (j : ℕ) (l : List Col) (r : List ℕ) (b : ℕ) :=
  ∀ {i n : ℕ} {s : List Col} {h : R}, i+s.length = j →
    Bid F G Z r (balance r b + 8)
      (Ticket F G B i s n (seed h) true true (s++l) (n+r.length))

theorem mean_shift (f : R → ℚ) (t : R) : mean3 (fun b => f (b-t)) = mean3 f := by
  have hh : ∀ t : R, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  have h1 : (1:R) - -1 = -1 := by decide
  have h2 : (-1:R) - 1 = 1 := by decide
  rcases hh t with rfl|rfl|rfl <;> simp [mean3,h1,h2] <;> ring

theorem Bid.center (h : iid F G Z (j::r)) (hj : j ∉ r) (t : R) (p : R → R → ℚ)
    (hp : ∀ x y, Bid F G Z r (p x y)
      (fun u k => F u (Z j) = x → G u (Z j) - x*t = y → P u k)) :
    Bid F G Z (j::r) (draw9 p) P := by
  have he : draw9 p = draw9 (fun x y => p x (y-x*t)) := by
    unfold draw9; simp only [mean_shift]
  rw [he]
  apply Bid.draw h hj
  intro x y
  refine (hp x (y-x*t)).move 0 (by simp) ?_
  intro u k hk hx hy
  rw [zero_add]; exact hk hx (by rw [hy])

theorem draw9_add (f : R → R → ℚ) (c : ℚ) :
    draw9 (fun x y => c+f x y) = c+draw9 f := by
  unfold draw9 mean3; ring

theorem draw9_split (f : R → R → ℚ) :
    draw9 f = (6*half (fun x => mean3 (f x)) + f 0 0 + 2*half (f 0))/9 := by
  unfold draw9 half mean3; ring

theorem draw9_le {f g : R → R → ℚ} (h : ∀ x y, f x y ≤ g x y) :
    draw9 f ≤ draw9 g := mean3_le (fun x => mean3_le (h x))

omit [Fintype Ω] [Nonempty Ω] in
theorem Ticket.extend {B : Columns} {i n n' m : ℕ} {s s' l : List Col} {d d' : Data}
    {cold sealed cold' sealed' : Bool} {a : Ω} {z : ℚ}
    (h : Ticket F G B i s' n' d' cold' sealed' l m a z)
    (he : ∀ u U price, DoneAt (F a) (G a) B i u U s n price d cold sealed →
      DoneAt (F a) (G a) B i u U s' n' (price+p) d' cold' sealed') :
    Ticket F G B i s n d cold sealed l m a (p+z) := by
  intro u U t ht
  rw [← add_assoc]
  exact h u U _ (he u U t ht)

theorem low_credit : ∀ (k : Depth) (m : Count) (p a b : Bool) (D : R),
    -3/4 ≤ credit k ⟨m,p,a,D⟩ b ∧ credit k ⟨m,p,a,D⟩ b ≤ 1/4 := by native_decide

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
