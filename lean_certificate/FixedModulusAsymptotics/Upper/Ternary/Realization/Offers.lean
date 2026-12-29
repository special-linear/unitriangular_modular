module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Cleanup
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

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}

variable {L N b t : ℕ} {u v w : ℚ}

variable {x y : List Col} {z : Col} {Z : Columns}

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {F E : Ω → Read}


def Shift (W : Space) (F E : Ω → Read) :=
  ∀ f : Read, ∃ d : Ω ≃ Ω, (∀ a, E (d a) = E a) ∧ ∀ z ∈ W, ∀ a, F (d a) z = F a z + f z

theorem Tiles.mem {r a : List ℕ} {k : Bool} (h : Tiles Z i l r t a k) :
    ∀ j ∈ r, Z j ∈ l := by
  induction h with
  | nil => simp
  | zero _ ih => exact fun _ hh => List.mem_cons_of_mem _ (ih _ hh)
  | one _ ih | pair _ _ ih | triple _ _ ih =>
    intro j hj
    simp only [List.mem_cons] at hj ⊢
    grind

omit [Fintype Ω] [Nonempty Ω] in
theorem shifts {r : List ℕ} (h : Shift W F E) (hw : ∀ i ∈ r, Z i ∈ W)
    (hp : Picks [] Z r) : Chain.free F E Z r := by
  intro j hj
  obtain ⟨f,_,hf⟩ := hp 0 (fun i => if i = j then 1 else 0)
  obtain ⟨d,hd,he⟩ := h f
  refine ⟨d,fun a => by rw [he _ (hw _ hj),hf j hj,ite_eq_left rfl],
    fun a => by rw [hd],?_⟩
  intro i hi hne a
  exact ⟨by rw [he _ (hw _ hi),hf i hi,ite_eq_right hne,add_zero],by rw [hd]⟩

omit [Fintype Ω] [Nonempty Ω] in
theorem first_fresh {r : List ℕ} (h : Chain.free F E Z r) :
    Pending.Graph.Fresh (draw F Z) r (fun _ => none) := by
  intro j hj
  obtain ⟨d,hd,_,he⟩ := h j hj
  exact ⟨d,fun _ => rfl,hd,fun i hi hne a => (he i hi hne a).1⟩

theorem Pool.offers (h : Pool L N l b t) (hw : Held W l)
    (hf : Shift W F E) (he : Shift W E F) (B : Columns) (ht : Chain.Tri B) (i : ℕ) :
    ∃ p d : Ω → ℚ, (∀ x, Orders (F x) B L i N l (p x)) ∧
      (∀ x, Requests (F x) (E x) B L i N l (d x)) ∧
      Pending.avg p ≤ value L b t + 437/1125*b+5324/10125*t+3*N ∧
      Pending.avg d ≤ value L b t - 992/3125*b-431/1000*t+10*N := by
  induction h generalizing i with
  | nil =>
    exact ⟨fun _ => 0,fun _ => 0,fun _ => .nil _,fun _ => .nil _,
      by simp [value,Pending.avg_const],by simp [value,Pending.avg_const]⟩
  | @push l o b t N k n hl hp h ih =>
    rw [held_append] at hw
    obtain ⟨p,d,hp',hd',ha,hb⟩ := ih hw.2 (i+l.length)
    obtain ⟨Z,hZ⟩ := realize_strip l i
    obtain ⟨r,a,c,hh,hr,hpick⟩ := hp.tiles hZ
    have hz : ∀ j ∈ r, Z j ∈ W := fun j hj => hw.1 _ (Tiles.mem hh _ hj)
    have h₁ := shifts hf hz hpick
    obtain ⟨q,hq,hq'⟩ := Conflict.Tiles.price B hh (first_fresh h₁)
    obtain ⟨e,he,he'⟩ := Chain.DP hh ht ⟨h₁,shifts he hz hpick⟩
    refine ⟨fun x => fund L*r.length+q x+p x,fun x => fund L*r.length+(e x-Chain.gain (F x) l)+d x,
      fun x => .push hl (hq x) (hp' x),fun x => .push hl (he x) (hd' x),?_,?_⟩
    · rw [Pending.avg_add,Pending.avg_add,Pending.avg_const]
      simp only [hr,Nat.cast_add,value,Pending.c,Pending.e,Nat.cast_one] at *
      linarith
    rw [Pending.avg_add,Pending.avg_add,Pending.avg_const]
    simp only [hr,Nat.cast_add,value,Nat.cast_one] at *
    linarith

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
