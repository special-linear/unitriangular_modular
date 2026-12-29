module

public meta import FixedModulusAsymptotics.Upper.Schedules.Replay
public import FixedModulusAsymptotics.Upper.Schedules.Replay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Seven

open Paths

set_option autoImplicit false

/-! Compute carrier costs on suffixes. Each state stores
the three excess charges, the nearest nonzero magnitude and a potential.
Zeros leave the entire state unchanged. -/

abbrev R := ZMod 7
abbrev State := Fin 13
abbrev Carrier := Fin 3

def mag (a : R) := min a.val (7-a.val)

def data (s : State) (i : ℕ) : ℕ :=
  (#[0, 0, 0, 0, 0,
     0, 2, 1, 1, 1,
     1, 0, 2, 2, 1,
     2, 1, 0, 3, 1,
     0, 1, 1, 2, 1,
     1, 1, 0, 3, 0,
     0, 1, 1, 1, 0,
     1, 0, 1, 3, 1,
     1, 1, 0, 1, 1,
     1, 0, 1, 2, 0,
     0, 0, 1, 2, 0,
     0, 1, 0, 1, 0,
     1, 0, 0, 3, 0] : Array ℕ)[5*s.val+i]?.getD 0

def first : List R → ℕ
  | [] => 0
  | a::l => if mag a = 0 then first l else mag a

def gain (x y : ℕ) := if x ≠ 0 ∧ x = y then 1 else 0

def repeats : List R → ℕ
  | [] => 0
  | a::l => repeats l + gain (mag a) (first l)

def level (u : Carrier) := [u.val+1]

def program (a : R) (u v : Carrier) : ℕ × ℕ :=
  (#[(2,71), (4,1606), (6,39281), (6,39281), (2,71), (4,1606), (4,1606), (6,39281), (2,71), (1,21), (3,356), (5,8031), (3,531), (3,171), (3,231), (2,106), (4,1781), (2,46), (2,46), (2,106), (4,1781), (5,8031), (1,21), (3,356), (3,231), (3,531), (3,171), (3,171), (3,231), (3,531), (4,1781), (2,46), (2,106), (3,356), (5,8031), (1,21)] : Array (ℕ × ℕ))[9*mag a+3*u.val+v.val]?.getD (0,0)

def charge (s : State) (u : Carrier) := 2*data s u.val + (1-data s 4)

theorem transitions : ∀ (s : State) (a : R), ∃ t : State,
    data t 3 = (if mag a = 0 then data s 3 else mag a) ∧
    ∀ u : Carrier, ∃ v : Carrier, let p := program a u v
      replay 7 a.val 10 (level u) (level v) 0 p.1 p.2 = true ∧
      2*p.1 + gain (mag a) (data s 3) + charge s v ≤ 4 + charge t u := by
  native_decide

theorem suffix (l : List R) : ∃ s : State, data s 3 = first l ∧
    ∀ u : Carrier, ∃ n, Chain 7 1 (level u) l n ∧
      2*n + repeats l ≤ 4*l.length + charge s u := by
  induction l with
  | nil => exact ⟨0,rfl,fun _ => ⟨0,.nil,Nat.zero_le _⟩⟩
  | cons a l ih =>
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨t,ht,he⟩ := transitions s a
    refine ⟨t,by rw [ht,hs,first],?_⟩
    intro u
    obtain ⟨v,hv,hp⟩ := he u
    obtain ⟨n,hn,hc⟩ := h v
    have hf := replay_sound (by decide : 0 < 7) hv
    rw [ZMod.natCast_zmod_val] at hf
    refine ⟨_,.cons (l := (program a u v).1) (by rwa [one_mul]) hn,?_⟩
    rw [hs] at hp
    rw [repeats,List.length_cons]
    omega

/-- The nonzero subsequence earns half a tap per equal-magnitude pair,
including pairs separated by zeros. The initial carrier is fixed to 1. -/
theorem single (l : List R) : ∃ n, Chain 7 1 [1] l n ∧
    2*n + repeats l ≤ 4*l.length + 5 := by
  obtain ⟨s,_,h⟩ := suffix l
  obtain ⟨n,hn,hc⟩ := h 0
  have cap : ∀ t : State, charge t 0 ≤ 5 := by native_decide
  exact ⟨n,hn,hc.trans (Nat.add_le_add_left (cap s) _)⟩

end UnitriangularModularDiameter.FixedModulus.Seven
