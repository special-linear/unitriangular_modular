module

public import FixedModulusAsymptotics.Upper.Ternary.Pending.Pending
public import FixedModulusAsymptotics.Upper.Ternary.Ternary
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


def c : ℚ := 437/1125
def e : ℚ := 5324/10125
def w : ℚ := 1-2*beta

variable {n : ℕ}

theorem w_pos : 0 < w := by norm_num [w,beta]

theorem adjacency {p : ℚ} (hp : p ≤ 2/3) :
    let A := (1-p)*2/3
    beta * ((A+p/3)/3) ≤ w * (4/27*A) := by
  dsimp only [beta,w]
  linarith

theorem adjacency_credit (h : RunData n) (loss : ℚ) (hl : beta*loss ≤ w*(4/27*h.starts)) :
    w*(b*n - 11/243) ≤ w*(h.score + terminal*h.p - a*h.p0) - beta*loss := by
  linarith [mul_le_mul_of_nonneg_left h.bound w_pos.le]

/-- Saving charged to the ordinary run, including the potential
carried at its two ends. -/
def saving (h : RunData n) (extra back u t : ℚ) :=
  w*(h.score + extra + a*(back-h.p0)) + 2*beta*n/3 - beta*u - beta*t/3

theorem terminal_step (h : RunData n) (u t m : ℚ)
    (hu : beta*u ≤ w*(4/27*h.starts)) (ht : 0 ≤ t) (hm : h.p/3+t/3 ≤ m) :
    2*((n:ℚ)+2)/3 - saving h m ((2+h.p-2*t)/9) u t ≤ c*(n+2:ℚ)+e := by
  have hh := adjacency_credit h u hu
  unfold saving
  norm_num [w,beta,a,b,c,e,terminal] at hh ⊢
  linarith

theorem ordinary_step (h : RunData n) (u : ℚ) (hu : beta*u ≤ w*(4/27*h.starts)) :
    2*((n:ℚ)+1)/3 - saving h 0 (h.p/3) u 0 ≤ c*(n+1:ℚ)+e := by
  have hh := adjacency_credit h u hu
  unfold saving
  norm_num [w,beta,a,b,c,e,terminal] at hh ⊢
  linarith [h.final.2]

theorem final_step (h : RunData n) (u : ℚ) (hu : beta*u ≤ w*(4/27*h.starts)) :
    2*(n:ℚ)/3 - saving h 0 0 u 0 ≤ c*n+1 := by
  have hh := adjacency_credit h u hu
  unfold saving
  norm_num [w,beta,a,b,c,terminal] at hh ⊢
  linarith [h.final.2]

/-- Each terminal choice records whether a pending
partner is present, whether it abuts J and whether J and D are visible. -/
def sends (pending adjacent j d : Bool) : ℚ :=
  if d || (adjacent && j) then 0 else if pending || j then 1 else 0

def win (pending adjacent j d : Bool) : ℚ :=
  if pending && j then if adjacent then 1 else if d then 3/4 else 0 else 0

def toss (f : Bool → ℚ) := (f false + 2*f true)/3
def ind (p : Bool) : ℚ := if p then 1 else 0

theorem terminal_check : ∀ p t : Bool, (t = true → p = true) →
    toss (fun j => toss (sends p t j)) = (2+ind p - 2*ind t)/9 ∧
    toss (fun j => toss (win p t j)) = (ind p+ind t)/3 := by
  intro p t; cases p <;> cases t <;> norm_num [toss,sends,win,ind]

end Pending

end Ternary

end UnitriangularModularDiameter.FixedModulus
