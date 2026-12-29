module

public import FixedModulusAsymptotics.Lower.Discretization.Grid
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

namespace Traces

namespace Path

open Finset

namespace Raw

set_option maxHeartbeats 600000


namespace Book

variable (b : Book)


def term (n i : ℕ) := up ((b.r^i * b.t i)^2 / (4*(b.w n - b.w i)))

def star (n : ℕ) : Bool :=
  all n (fun i => decide (i = 0 ∨ b.w i < b.w n)) &&
  decide (1 + ((List.range n).map (fun i => if i = 0 then 0 else b.term n i)).sum ≤ b.w n)

def threshold := b.t b.L ^ 2 / (b.r * (1-b.r))

def next (n i : ℕ) (p : ℚ × Bool) : ℚ × Bool :=
  let v := b.f i ^ 2 * (b.r ^ 2 * p.1 + b.t (n-1-i)^2)
  let a := b.C*b.t i / (b.base*b.t n)
  let d := 1 - a^2*v
  let q := if n = 2*b.L ∧ i+1 = b.L then b.threshold else up (v/d)
  (q,p.2 && decide (0 < d ∧ v/d ≤ q ∧ 0 ≤ q))

def progress (n : ℕ) : ℕ → ℚ × Bool
  | 0 => (0,true)
  | i+1 => b.next n i (progress n i)

def pass : Bool :=
  all b.L (fun i => b.star (i+1)) &&
  all (2*b.L) (fun i => decide (i < 8) || (b.progress (i+1) (i+1)).2)

theorem step_ok {n k : ℕ} (h : (b.progress n k).2 = true) (i : ℕ) (hi : i < k) :
    let v := b.f i ^ 2 * (b.r ^ 2 * (b.progress n i).1 + b.t (n-1-i)^2)
    let a := b.C*b.t i / (b.base*b.t n)
    0 < 1-a^2*v ∧ v/(1-a^2*v) ≤ (b.progress n (i+1)).1 ∧ 0 ≤ (b.progress n (i+1)).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [progress] at h
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
    · exact of_decide_eq_true hq
    exact ih hp hi

theorem progress_ok (h : b.pass = true) (n : ℕ) (hn : 8 < n) (hn' : n ≤ 2*b.L) :
    (b.progress n n).2 = true := by
  have hh := all_spec (Bool.and_eq_true_iff.mp h).2 (n-1) (by omega)
  simpa [show ¬n-1 < 8 by omega,show n-1+1 = n by omega] using hh

end Book

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
