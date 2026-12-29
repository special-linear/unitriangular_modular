module

public import FixedModulusAsymptotics.Upper.Ternary.Three
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Pending

open Finset

set_option maxHeartbeats 1000000


/-! Weighted estimate for the pending list. Sites are indexed by the
number of sites remaining, including the current one. -/

def a : ℚ := 7/18
def b : ℚ := 7/27
def terminal : ℚ := 61/162

def E : ℕ → ℚ
  | 0 => 0
  | 1 => 2*terminal/3
  | n+2 => b*(n+2:ℚ) - 28/729 - 5/81*(-1/3:ℚ)^(n+2)

def P : ℕ → ℚ
  | 0 => terminal
  | 1 => (1+2*terminal)/3
  | n+2 => b*(n+2:ℚ) + a - 28/729 + 5/81*(-1/3:ℚ)^(n+2)

def C : ℕ → ℚ
  | 0 => 0
  | 1 => 101/486
  | _+2 => 2/9

def G (n : ℕ) := C n - C (n-1)/3

def W : ℕ → ℚ
  | 0 => 0
  | n+1 => 1 + E n - C (n+1) - P (n+1)

def L (n : ℕ) := G n - W n

theorem E_rec (n : ℕ) : E (n+1) = (E n + 2*P n)/3 := by
  match n with
  | 0 | 1 => norm_num [E,P,b,terminal]
  | n+2 =>
    simp only [E,P,b,a,Nat.cast_succ,pow_succ]
    ring

theorem W_rec (n : ℕ) : 3*W (n+1) = 1+E n-(P n + C n) := by
  match n with
  | 0 | 1 => norm_num [W,C,E,P,b,a,terminal]
  | n+2 =>
    simp only [W,C,E,P,b,a,Nat.cast_succ,pow_succ]
    ring

theorem L_rec (n : ℕ) : 3*L (n+2) + L (n+1) = C n/3 := by
  match n with
  | 0 | 1 => norm_num [L,W,G,C,E,P,b,a,terminal]
  | n+2 =>
    simp only [L,G,W,C,E,P,b,a,show ∀ i:ℕ, i+2-1=i+1 from fun i => by omega,Nat.cast_succ,pow_succ]
    ring

theorem L_range (n : ℕ) : 0 ≤ L n ∧ L n ≤ 2/81 := by
  have hh : ∀ i, i ≤ 3 → 0 ≤ L i ∧ L i ≤ 2/81 := by
    intro i hi
    have hg : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hg with rfl|rfl|rfl|rfl <;> norm_num [L,W,G,C,E,P,b,a,terminal]
  induction n with
  | zero => exact hh 0 (by decide)
  | succ n ih =>
    by_cases h : n < 3
    · exact hh _ h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    have he := L_rec (k+2)
    rw [C,show k+2+2 = 3+k+1 by omega,show k+2+1 = 3+k by omega] at he
    obtain ⟨h0,h1⟩ := ih
    constructor <;> linarith

theorem L_move (n : ℕ) : L n ≤ 3*L (n+1) := by
  match n with
  | 0 | 1 | 2 => norm_num [L,W,G,C,E,P,b,a,terminal]
  | n+3 =>
    have he := L_rec (n+2)
    rw [C] at he
    linarith [(L_range (n+3)).2]

theorem G_range (n : ℕ) : 4/27 ≤ G (n+1) ∧ C n / 3 ≤ G (n+1) := by
  match n with
  | 0 | 1 | _+2 => norm_num [G,C]

theorem W_nonneg (n : ℕ) : 0 ≤ W (n+1) := by
  have he := (L_range (n+1)).2
  unfold L at he
  linarith [(G_range n).1]

/-- Blocked sites have a chord to a pending vertex other than the last.
At a free site a pending path may skip the site. At a neighbor the
path can also extend, excluding all later neighbors of its old end. -/
inductive Mark where
  | blocked | free | neighbor
  deriving DecidableEq

open Mark

def allowance : List Mark → ℚ
  | [] => 0
  | blocked::l => allowance l/3
  | _::l => G (l.length+1) + allowance l/3

def available : List Mark → ℚ
  | [] => 0
  | free::l => G (l.length+1) + available l/3
  | _::l => available l/3

def loss : List Mark → ℚ
  | [] => 0
  | neighbor::l => W (l.length+1) + (loss l + available l)/3
  | _::l => loss l/3

theorem allowance_le (l : List Mark) : 0 ≤ allowance l ∧ allowance l ≤ C l.length := by
  induction l with
  | nil => simp [allowance,C]
  | cons m l ih =>
    have hh := (G_range l.length).1
    have hg : C (l.length+1) = G (l.length+1) + C l.length/3 := by simp [G]
    obtain ⟨hl,hu⟩ := ih
    cases m <;> simp only [allowance,List.length_cons] <;> constructor <;> linarith

theorem loss_nonneg (l : List Mark) : 0 ≤ loss l ∧ 0 ≤ available l := by
  induction l with
  | nil => simp [loss,available]
  | cons m l ih =>
    obtain ⟨hl,hu⟩ := ih
    cases m <;> simp only [loss,available] <;>
      constructor <;> linarith [W_nonneg l.length,(G_range l.length).1]

/-- Three inequalities absorb the excess multiplicity of the available
non-neighbors. They count all induced paths without listing them. -/
theorem weighted (l : List Mark) :
    loss l ≤ allowance l ∧
    loss l + available l - allowance l ≤ 3*L (l.length+1) ∧
    loss l + 2*available l - allowance l ≤ C l.length := by
  induction l with
  | nil => norm_num [loss,available,allowance,L,G,W,E,P,C,terminal]
  | cons m l ih =>
    obtain ⟨hx,hy,hz⟩ := ih
    have hh := L_rec l.length
    have hw := L_move (l.length+1)
    have hg : C (l.length+1) = G (l.length+1) + C l.length/3 := by simp [G]
    obtain ⟨hf,hf'⟩ := G_range l.length
    have hl := (allowance_le l).2
    have hd := (loss_nonneg l).1
    have hm : W (l.length+1) = G (l.length+1) - L (l.length+1) := by simp [L]
    have hp := (L_range (l.length+1)).1
    cases m <;> simp only [loss,available,allowance,List.length_cons] <;>
      refine ⟨?_,?_,?_⟩ <;> linarith

def value (l : List Mark) := P l.length + C l.length - loss l

theorem value_ge (l : List Mark) : P l.length ≤ value l := by
  unfold value
  linarith [(weighted l).1,(allowance_le l).2]

theorem value_adjacent (l : List Mark) : P (l.length+1) + 4/27 ≤ value (blocked::l) := by
  have hh := (G_range l.length).1
  unfold G at hh
  simp only [Nat.add_sub_cancel] at hh
  simp only [value,List.length_cons,loss]
  linarith [(weighted l).1,(allowance_le l).2]

theorem value_stop (l : List Mark) : value l ≤ 1 + E l.length := by
  have he := W_rec l.length
  unfold value
  linarith [W_nonneg l.length,(loss_nonneg l).1]

theorem value_miss (m : Mark) (l : List Mark) :
    value (m::l) ≤ (value l + 2*(1 + E l.length))/3 := by
  have he := W_rec (l.length+1)
  have hh := W_rec l.length
  rw [W] at hh
  have ht := W_nonneg l.length
  rw [W] at ht
  cases m <;> simp only [value,List.length_cons,loss,W] <;>
    linarith [(loss_nonneg l).2]

theorem value_hit (l u : List Mark) (hl : u.length = l.length)
    (hu : allowance u ≤ available l) :
    value (neighbor::l) ≤ (value l + value u + (1 + E l.length))/3 := by
  have hh := W_rec l.length
  rw [W] at hh
  simp only [value,List.length_cons,hl,loss,W]
  linarith [(weighted u).1]


theorem pow_range (n : ℕ) :
    -(1/9:ℚ) ≤ (-1/3:ℚ)^(n+2) ∧ (-1/3:ℚ)^(n+2) ≤ 1/9 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by omega,pow_succ]
    constructor <;> linarith [ih.1,ih.2]

theorem start_bound (n : ℕ) (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1/3) :
    b*n - 11/243 ≤ (1-p)*E n + p*P n - a*p := by
  match n with
  | 0 | 1 => norm_num [E,P,b,a,terminal]; linarith
  | n+2 =>
    have he : b*((n+2:ℕ):ℚ) - 11/243 ≤ E (n+2) := by
      rw [E]; push_cast; linarith [(pow_range n).2]
    have hu : b*((n+2:ℕ):ℚ) - 11/243 + a ≤ P (n+2) := by
      rw [P]; push_cast; linarith [(pow_range n).1]
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 1-p by linarith),
      mul_le_mul_of_nonneg_left hu hp]

/-- At every step the next evaluation is uniform in the ternary field.
The list marks refer to the unexamined sites. -/
inductive State
  | empty
  | waiting (l : List Mark)

open State

def reward (r : ℕ) : State → ℚ
  | empty => E r
  | waiting l => value l

def prob : State → ℚ
  | empty => 0
  | waiting _ => 1

/-- The nonzero evaluations are unordered. From a nonempty pending list,
at most one of them can extend the induced path. -/
inductive Branch : ℕ → State → State → State → State → ℚ → ℚ → Prop where
  | beginRun (l : List Mark) (z : ℚ) (hz : P l.length + z ≤ value l) :
    Branch l.length empty empty (waiting l) (waiting l) 0 (2*z/3)
  | finish (m : Mark) (l : List Mark) :
    Branch l.length (waiting (m::l)) (waiting l) empty empty (2/3) 0
  | extend (l u : List Mark) (hl : u.length = l.length) (hu : allowance u ≤ available l) :
    Branch l.length (waiting (neighbor::l)) (waiting l) (waiting u) empty (1/3) 0

theorem Branch.step {n : ℕ} {s t u v : State} {m z : ℚ} (h : Branch n s t u v m z) :
    reward (n+1) s + z ≤ m + (reward n t + reward n u + reward n v)/3 ∧
    (prob t + prob u + prob v)/3 ≤ 2/3 := by
  cases h with
  | beginRun l z hz =>
    simp only [reward,prob,E_rec]
    constructor <;> linarith
  | finish m l =>
    simp only [reward,prob]
    constructor <;> linarith [value_miss m l]
  | extend l u hl hu =>
    simp only [reward,prob]
    constructor <;> linarith [value_hit l u hl hu]

structure RunData (n : ℕ) where
  p0 : ℚ
  p : ℚ
  score : ℚ
  starts : ℚ
  initial : 0 ≤ p0 ∧ p0 ≤ 1/3
  final : 0 ≤ p ∧ p ≤ 2/3
  telescope : (1-p0)*E n + p0*P n + 4/27*starts ≤ score + terminal*p

theorem RunData.bound {n : ℕ} (h : RunData n) :
    b*n - 11/243 + 4/27*h.starts ≤ h.score + terminal*h.p - a*h.p0 := by
  linarith [h.telescope,start_bound n h.p0 h.initial.1 h.initial.2]


end Pending

end Ternary

end UnitriangularModularDiameter.FixedModulus
