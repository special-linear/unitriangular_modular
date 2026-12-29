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

local notation "G" => Unitriangular d 8

open Paths

namespace Eight

abbrev R := ZMod 8

/-- Base-five tap programs indexed by input, desired visit and final magnitude. -/
def route (u v : ℕ) (x : R) : ℕ × ℕ :=
  (#[
  (2,71), (1,21), (2,46), (3,171), (4,796),
  (4,1606), (3,356), (2,106), (3,231), (4,856),
  (6,39281), (5,8031), (4,1781), (3,531), (4,1156),
  (100,0), (100,0), (100,0), (100,0), (100,0),
  (2,71), (100,0), (1,21), (100,0), (2,46),
  (100,0), (100,0), (100,0), (100,0), (100,0),
  (6,39281), (3,531), (4,1781), (5,8031), (4,1156),
  (4,1606), (3,231), (2,106), (3,356), (4,856),
  (2,71), (3,171), (2,46), (1,21), (4,796)] : Array (ℕ × ℕ))[
    5*(3*(u-1)+(v-1))+mag x]?.getD (100,0)

def cost (u v : ℕ) (x : R) := (route u v x).1
def ok (u v : ℕ) (x : R) := replay 8 x.val 12 [u] [v] 0 (cost u v x) (route u v x).2

theorem flow {u v : ℕ} {x : R} (h : ok u v x = true) :
    Flow 8 [u] [v] 0 x (cost u v x) := by
  have hh := replay_sound (m := 8) (y := x.val) (by decide) h
  rwa [ZMod.natCast_zmod_val] at hh

def odd (a : R) := a.val%2
def carrier (c : ℕ) (a : R) := if odd a = 0 then 2 else c
def credit (a : R) := if odd a = 0 then 20 else 0
def P (l : List R) := (l.map (fun x => 10 + 2*odd x)).sum

/-- Local carrier choices modulo eight, including the switch at the last odd position. -/
theorem local_choice : ∀ a h z r : R, a = 1 ∨ a = -1 → ∃ b v : R,
    (b = 1 ∨ b = -1) ∧ b*b = 1 ∧
    let H := h+v*r
    let t := r-b*H
    ok (carrier 1 H) (carrier 1 h) t = true ∧
    ok (carrier 3 H) (carrier 3 h) t = true ∧
    credit H + (2*fee b a v + charge 1 (z+v) + charge 3 (z+v) +
      cost (carrier 1 H) (carrier 1 h) t + cost (carrier 3 H) (carrier 3 h) t)
      ≤ 10 + 2*odd r + credit h := by native_decide

theorem paired (g : G) (p i j : I) (k : ℕ) (hg : Head g p k)
    (hi : i ≤ p) (hj : p < j) (Y : I → R) (hy : Clean g p Y)
    (a : R) (ha : a = 1 ∨ a = -1) :
    Run g p i j Y a 3 (carrier 1 (Y i)) (carrier 3 (Y i))
      (2*(k*budget 8 k) + P (win p j (matrix g i)) + credit (Y i)) := by
  induction j using Fin.induction generalizing Y a with
  | zero => simp at hj
  | succ e ih =>
    have he : e.succ.val = e.castSucc.val + 1 := rfl
    by_cases h : p < e.castSucc
    · obtain ⟨b,v,hb,hb',h1,h3,hc⟩ :=
        local_choice a (Y i) (Y e.castSucc) (matrix g i e.castSucc) ha
      have hh := ih h _ (clean_inc hy h v) b hb
      refine (hh.add hi h hb' (flow h1) (flow h3) a).weaken ?_
      rw [win_end _ _ h]
      simp only [P,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,inc]
      omega
    exact (Run.init _ _ _ _ _ hg (by omega) _ _ _ hy _ _).weaken (by omega)

end Eight

end Sweep

end UnitriangularModularDiameter.FixedModulus
