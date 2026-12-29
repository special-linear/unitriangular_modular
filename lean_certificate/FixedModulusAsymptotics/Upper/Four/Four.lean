module

public meta import FixedModulusAsymptotics.Upper.Sweeps.Run
public import FixedModulusAsymptotics.Upper.Sweeps.Run
public meta import FixedModulusAsymptotics.Upper.Schedules.Replay
public import FixedModulusAsymptotics.Upper.Schedules.Replay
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

namespace Sweep

open Binary Finset

variable {d : ℕ}

local notation "I" => Fin (d+1)

local notation "G" => Unitriangular d 4

open Paths

namespace Four

abbrev R := ZMod 4

/-- Base-five tap programs indexed by input, desired visit and final magnitude. -/
def route (u v : ℕ) (x : R) : ℕ × ℕ :=
  (#[
  (2,71), (1,21), (2,46),
  (4,856), (3,231), (2,106),
  (100,0), (100,0), (100,0),
  (100,0), (100,0), (100,0),
  (2,46), (100,0), (1,21),
  (100,0), (100,0), (100,0),
  (2,71), (1,21), (2,46),
  (4,856), (3,231), (2,106),
  (100,0), (100,0), (100,0)] : Array (ℕ × ℕ))[
    3*(3*(u-1)+(v-1))+mag x]?.getD (100,0)

def cost (u v : ℕ) (x : R) := (route u v x).1
def ok (u v : ℕ) (x : R) := replay 4 x.val 12 [u] [v] 0 (cost u v x) (route u v x).2

theorem flow {u v : ℕ} {x : R} (h : ok u v x = true) :
    Flow 4 [u] [v] 0 x (cost u v x) := by
  have hh := replay_sound (m := 4) (y := x.val) (by decide) h
  rwa [ZMod.natCast_zmod_val] at hh

/- The three phases are the zero suffix, the middle interval and the
odd interval, in order from right to left. -/
def bit (a : R) : ℕ := a.val%2
def phase (a : R) : R := if bit a = 1 then 1 else a
def adv (a r : R) : R := if a = 1 then 1 else if r = 0 then a else phase r
def special (a r : R) : ℕ := if a = 1 then bit r else if r = 0 then 0 else 1
def dc (a : R) : ℕ := if a = 1 then 1 else 2
def reserve (a : R) := if a = 1 then 0 else 4

def countAux : List R → R → ℕ
  | [], _ => 0
  | r :: rs, a => special a r + countAux rs (adv a r)

def count (xs : List R) (a : R) := countAux xs.reverse a

theorem count_add (xs : List R) (a r : R) :
    count (xs++[r]) a = special a r + count xs (adv a r) := by
  simp [count,countAux]

theorem direct_local : ∀ a r : R,
    ok (dc (adv a r)) (dc a) r = true ∧
    cost (dc (adv a r)) (dc a) r + special a r + reserve (adv a r) ≤ 2 + reserve a := by
  native_decide

theorem direct (xs : List R) (a : R) :
    ∃ n, Walk xs (dc a) n ∧ n + count xs a ≤ 2*xs.length + reserve a := by
  induction xs using List.reverseRecOn generalizing a with
  | nil => exact ⟨0,⟨dc a,fun l k h => by simpa⟩,by simp [count,countAux]⟩
  | append_singleton xs r ih =>
    obtain ⟨n,h,hc⟩ := ih (adv a r)
    obtain ⟨ho,ht⟩ := direct_local a r
    refine ⟨_,h.add (flow ho),?_⟩
    rw [count_add,List.length_append,List.length_singleton]
    omega

theorem single (xs : List R) (r : R) :
    ∃ n b, Chain 4 1 [b] (xs++[r]) n ∧ n + count xs (phase r) ≤ 2*xs.length+6 := by
  have he : adv 0 r = phase r := by revert r; native_decide
  obtain ⟨n,h,hc⟩ := direct (xs++[r]) 0
  obtain ⟨b,hb⟩ := h.finish
  rw [count_add,he,List.length_append,List.length_singleton] at hc
  have : reserve 0 = 4 := by decide
  exact ⟨n,b,hb,by omega⟩

def col (z v : R) := fee 1 1 v + charge 1 (z+v)
def row (h r v : R) := cost (phase (h+v*r)).val (phase h).val (r-(h+v*r))
def legal (h r v : R) := ok (phase (h+v*r)).val (phase h).val (r-(h+v*r))

theorem image : ∀ z : R, charge 1 z + bit z = 2 := by native_decide

theorem local_step : ∀ h r v : R, h ≠ 0 → adv (phase h) r = phase h →
    (v = 0 ∨ v = 1 ∧ special (phase h) r = 0) →
    legal h r v = true ∧ phase (h+v*r) = phase h ∧ row h r v ≤ 1 + special (phase h) r := by
  native_decide

theorem change_phase : ∀ h r z : R, h ≠ 0 → adv (phase h) r ≠ phase h →
    phase h = 2 ∧ phase (h+r) = 1 ∧ adv (phase h) r = 1 ∧
    legal h r 1 = true ∧ row h r 1 ≤ 4 ∧ col z 1 ≤ 3 := by
  native_decide

theorem zeros : ∀ r z : R, phase (0+1*r) = adv 0 r ∧ col z 1 ≤ 3 := by native_decide

/-- At each free position put one zero and two ones in the three trials.
The output offset is the parity of the sum of the three partial columns. -/
theorem three : ∀ z y x : R, ∃ a b c : R, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
    (c = 0 ∨ c = 1) ∧ bit (a+b+c) = 0 ∧ col z a + col y b + col x c ≤ 8 + bit (z+y+x) := by
  native_decide

theorem forced : ∀ z : R, col z 0 ≤ 4 := by native_decide

theorem shift : ∀ x y z a b c w : R, bit (a+b+c) = 0 →
    bit (x+a*w+(y+b*w)+(z+c*w)) = bit (x+y+z) := by native_decide

theorem dup : ∀ z : R, bit (z+z+z) = bit z := by native_decide
theorem phase_cases : ∀ h : R, phase h = 1 ∨ phase h = 2 ∨ h = 0 := by native_decide
theorem phase_ne : ∀ h : R, phase h ≠ 0 → h ≠ 0 := by native_decide

end Four

end Sweep

end UnitriangularModularDiameter.FixedModulus
