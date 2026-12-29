module

public meta import FixedModulusAsymptotics.Upper.Sweeps.Track
public import FixedModulusAsymptotics.Upper.Sweeps.Track
public meta import FixedModulusAsymptotics.Upper.Seven.Sparse
public meta import FixedModulusAsymptotics.Upper.Seven.Seven
public meta import Mathlib.Algebra.Field.ZMod
public import FixedModulusAsymptotics.Upper.Seven.Sparse
public import FixedModulusAsymptotics.Upper.Seven.Seven
public import Mathlib.Algebra.Field.ZMod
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


namespace Field7

instance prime : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev R := ZMod 7
variable {α : Type} [Fintype α]

open Track
theorem unit : Rule 7 := by unfold Rule; native_decide

variable (f : Track.Vec 7 α → R) (hf : f 0 = 0)

theorem optimal : ∀ (s : Seven.State) (r : R), ∃ t : Seven.State,
    Seven.data t 3 = (if mag r = 0 then Seven.data s 3 else mag r) ∧
    ∀ u : R, u ≠ 0 → ∃ b : R, b ≠ 0 ∧
      2*tap u b r + Seven.gain (mag r) (Seven.data s 3) +
        Seven.charge s ⟨mag b-1, by unfold mag; omega⟩ ≤
      4 + Seven.charge t ⟨mag u-1, by unfold mag; omega⟩ := by
  native_decide

abbrev ix (u : R) : Seven.Carrier := ⟨mag u-1, by unfold mag; omega⟩

include hf in
theorem smart (xs : List (Track.Vec 7 α)) :
    ∃ s : Seven.State, Seven.data s 3 = Seven.first (xs.map f) ∧
      ∀ u : R, u ≠ 0 → ∀ w, ∃ n t, Pass f u w xs n t ∧ t ≤ support xs ∧
        2*n + Seven.repeats (xs.map f) ≤ 4*xs.length + Seven.charge s (ix u) := by
  induction xs with
  | nil => exact ⟨0,rfl,fun _ _ _ => ⟨_,_,.nil,le_rfl,by simp [Seven.repeats]⟩⟩
  | cons x xs ih =>
    obtain ⟨s,hs,hh⟩ := ih
    obtain ⟨s',hs',ht⟩ := optimal s (f x)
    refine ⟨s',by rw [hs',hs,List.map_cons,Seven.first]; rfl,?_⟩
    intro u hu w
    obtain ⟨b,hb,hc⟩ := ht u hu
    obtain ⟨n,t,hp,hl,hr⟩ := hh _ hb (norm b (f x) x w)
    refine ⟨_,_,.cons hb hp,?_,?_⟩
    · have h : live (x - f x • w) ≤ live x := by
        by_cases hx : x = 0 <;> simp [hx,hf,live]
        split <;> omega
      exact Nat.add_le_add h hl
    rw [hs] at hc
    rw [List.map_cons,Seven.repeats,List.length_cons]
    change 2*tap u b (f x) + Seven.gain (Seven.mag (f x)) (Seven.first (xs.map f)) +
      Seven.charge s (ix b) ≤ 4 + Seven.charge s' (ix u) at hc
    omega


include hf in
theorem seen (xs : List (Track.Vec 7 α)) :
    mag (f (front xs)) = 0 ∨ mag (f (front xs)) = Seven.first (xs.map f) := by
  have he : mag (f 0) = 0 := by rw [hf]; decide
  induction xs with
  | nil => exact .inl he
  | cons x xs ih =>
    rw [front,List.map_cons,Seven.first]
    by_cases h : x = 0
    · subst x
      rw [ite_eq_left rfl,ite_eq_left (show Seven.mag (f 0) = 0 from he)]
      exact ih
    rw [ite_eq_right h]
    by_cases hm : mag (f x) = 0
    · exact .inl hm
    rw [ite_eq_right (show Seven.mag (f x) ≠ 0 from hm)]
    exact .inr rfl

include hf in
theorem savings (xs : List (Track.Vec 7 α)) :
    links (matching f) xs ≤ Seven.repeats (xs.map f) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [links,List.map_cons,Seven.repeats,add_comm (Seven.repeats _)]
    refine Nat.add_le_add ?_ ih
    unfold matching same Seven.gain
    split
    · rename_i h
      have hh := (seen _ hf xs).resolve_left (by omega)
      rw [ite_eq_left (show Seven.mag (f x) ≠ 0 ∧ Seven.mag (f x) = _ from
        ⟨h.1,h.2.trans hh⟩)]
    omega

end Field7

end Sweep

end UnitriangularModularDiameter.FixedModulus
