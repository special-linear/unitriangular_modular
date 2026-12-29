module

public meta import FixedModulusAsymptotics.Upper.Ternary.Conflict.Terminal
public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Terminal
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

namespace Conflict

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three Pending

open Pending.Graph

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]


def scored (B : Columns) (j : ℕ) (q : Q) (x y : R) :=
  charge B j q x y - w*a*present (send j q x y)

def toy (near : Bool) (a b x y : R) :=
  let wins := if x = 0 then false else
    near || decide (y ≠ 0 ∧ (x+a ≠ 0 ∨ y+b ≠ 0))
  (nz x : ℚ) + (nz y : ℚ) - w*ind wins +
    (if x = 0 then beta*ind near else 0) -
    w*Pending.a * (if y = 0 then if x = 0 then 1 else if near then 0 else 1 else 0)

theorem check_terminal : ∀ t : Bool, ∀ b d : R,
    mean3 (fun x => mean3 (toy t b d x)) + w*terminal + w*11/243 ≤ c*2+e := by
  native_decide

theorem terminal_score (B : Columns) (j : ℕ) (q : Q) :
    mean3 (fun x => mean3 (scored B j q x)) + w*terminal*present q + w*11/243 ≤ c*2+e := by
  cases q with
  | none =>
    have h1 : (1:R) ≠ 0 := by decide
    have h2 : (-1:R) ≠ 0 := by decide
    norm_num [mean3,scored,charge,send,covers,near,present,ind,h1,h2,nz,beta,c,e,w,a]
  | some p =>
    have hh : scored B j (some p) = toy (near j (some p))
        (p.r*form B p.loc j (B j)) (p.r*form B p.loc j (B (j+1))) := by
      funext x y
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hd : p.loc+1 = j <;>
        simp [scored,charge,send,covers,near,present,ind,link,toy,hx,hy,hd]
    rw [hh,show present (some p) = 1 by rfl,mul_one]
    exact check_terminal _ _ _

theorem terminal_out (j : ℕ) (q : Q) :
    mean3 (fun x => mean3 (fun y => present (send j q x y))) ≤ 1/3 := by
  have h1 : (1:R) ≠ 0 := by decide
  have h2 : (-1:R) ≠ 0 := by decide
  cases q with
  | none => norm_num [mean3,send,present,near,h1,h2,ind]
  | some p =>
    by_cases h : p.loc+1 = j <;> norm_num [mean3,send,present,near,h1,h2,ind,h]

def exposed (q : Ω → Q) (x : Ω → R) :=
  ∃ e : Ω ≃ Ω, (∀ a, q (e a) = q a) ∧ (∀ a, x (e a) = x a + 1)

omit [Nonempty Ω] in
theorem two_draws (q : Ω → Q) (x y : Ω → R) (F : Q → R → R → ℚ)
    (hx : exposed q x) (hy : ∃ e : Ω ≃ Ω, (∀ a, q (e a) = q a) ∧
        (∀ a, y (e a) = y a + 1) ∧ (∀ a, x (e a) = x a)) :
    avg (fun a => F (q a) (x a) (y a)) =
      avg (fun a => mean3 (fun b => mean3 (F (q a) b))) := by
  obtain ⟨s,hq,hs⟩ := hx
  obtain ⟨t,hu,ht,hv⟩ := hy
  exact (avg_cycle (fun a => (q a,x a)) y (fun u => F u.1 u.2) t (by simp [hu,hv]) ht).trans
    (avg_cycle q x (fun p b => mean3 (F p b)) s hq hs)

theorem terminal_mean (B : Columns) (j : ℕ) (q : Ω → Q) (x y : Ω → R)
    (hx : exposed q x) (hy : ∃ e : Ω ≃ Ω, (∀ a, q (e a) = q a) ∧
        (∀ a, y (e a) = y a + 1) ∧ (∀ a, x (e a) = x a)) :
    let t := fun z => send j (q z) (x z) (y z)
    avg (fun z => charge B j (q z) (x z) (y z)) - w*a*avg (fun z => present (t z)) +
      w*terminal*avg (fun z => present (q z)) + w*11/243 ≤ c*2+e ∧
    avg (fun z => present (t z)) ≤ 1/3 := by
  constructor
  · have hh := avg_le (fun z => terminal_score B j (q z))
    rw [avg_add,avg_const,avg_const,avg_add,avg_mul,← two_draws q x y _ hx hy] at hh
    unfold scored at hh
    rwa [avg_sub,avg_mul] at hh
  refine (two_draws q x y (fun p b d => present (send j p b d)) hx hy).le.trans ?_
  exact (avg_le (fun z => terminal_out j (q z))).trans_eq (avg_const _)

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
