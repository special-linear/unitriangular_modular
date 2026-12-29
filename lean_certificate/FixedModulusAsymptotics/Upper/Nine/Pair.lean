module

public meta import FixedModulusAsymptotics.Upper.Schedules.Replay
public import FixedModulusAsymptotics.Upper.Schedules.Replay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Nine

open Paths Binary

set_option autoImplicit false

abbrev R := ZMod 9
abbrev Pair := R × R


def mag (a : R) := min a.val (9-a.val)

/-- The two base-five programs share the input visit. -/
def single (x : ℕ) : ℕ × ℕ := match x with
  | 0 => (2,47)
  | 1 => (1,22)
  | 2 => (2,72)
  | 3 => (3,322)
  | _ => (4,1572)

def program (x y : ℕ) : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) :=
  match x, y with
  | 2,3 => ([1,2],(2,572),(2,347))
  | 2,4 => ([1,2],(2,572),(3,1697))
  | 3,3 => ([1,2],(3,1822),(2,347))
  | 3,4 => ([1,3],(3,2822),(2,347))
  | 4,3 => ([1,2],(4,8072),(2,347))
  | 4,4 => ([1,3],(4,9072),(2,347))
  | _,_ => ([1], single x, single y)

def price (v : Pair) : ℕ :=
  let p := program (mag v.1) (mag v.2)
  p.2.1.1 + p.2.2.1

theorem prepend {l : List R} {n : ℕ} (a b : R) (h : Chain 9 1 [1] l n) :
    Chain 9 1 [1] (a::b::l) (price (a,b)+n) := by
  have check : ∀ a b : R, let p := program (mag a) (mag b)
      replay 9 a.val 12 [1] p.1 0 p.2.1.1 p.2.1.2 = true ∧
      replay 9 b.val 12 p.1 [1] 0 p.2.2.1 p.2.2.2 = true := by native_decide
  obtain ⟨ha,hb⟩ := check a b
  have ha' := replay_sound (by decide : 0 < 9) ha
  have hb' := replay_sound (by decide : 0 < 9) hb
  rw [ZMod.natCast_zmod_val] at ha' hb'
  unfold price
  dsimp only
  rw [Nat.add_assoc]
  exact .cons (by rwa [one_mul]) (.cons (by rwa [one_mul]) h)

theorem last (a : R) : ∃ n ≤ 4, Chain 9 1 [1] [a] n := by
  have check : ∀ x : R, (single (mag x)).1 ≤ 4 ∧
      replay 9 x.val 12 [1] [1] 0 (single (mag x)).1 (single (mag x)).2 = true := by
    native_decide
  obtain ⟨hn,h⟩ := check a
  have ha := replay_sound (by decide : 0 < 9) h
  rw [ZMod.natCast_zmod_val] at ha
  exact ⟨_+0,hn,.cons (by rwa [one_mul]) .nil⟩

/-- Average over translations along one line in the image. -/
def avg (P : Pair → ℕ) (u v : Pair) := ∑ t : R, P (v + t • u)

theorem cap : ∀ x : Pair, price x ≤ 8 := by native_decide

/-- If the mean were too high, take a point above the mean, then
repeat for its line average. Two such choices suffice. -/
theorem finite_test : ∀ x : Pair, 44 < 9 * price x →
    ∀ y : Pair, 44 < avg price x y →
      ∀ z : Pair, avg (avg price x) y z ≤ 9 * 44 := by native_decide

end UnitriangularModularDiameter.FixedModulus.Nine
