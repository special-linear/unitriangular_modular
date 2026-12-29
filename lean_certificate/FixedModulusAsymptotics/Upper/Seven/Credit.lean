module

public import FixedModulusAsymptotics.Upper.Seven.Projection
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
open Track

variable {α : Type} [Fintype α] [DecidableEq α]

def nominal (w : Track.Vec 7 α) (xs : List (Track.Vec 7 α)) := (xs.map (fun x => pen (dot w x))).sum

theorem nominal_sum (xs : List (Track.Vec 7 α)) :
    ∑ w, nominal w xs = 2*xs.length*Fintype.card (Track.Vec 7 α) := by
  induction xs with
  | nil => simp [nominal]
  | cons x xs ih =>
    have he (w : Track.Vec 7 α) : nominal w (x::xs) = pen (dot w x) + nominal w xs := rfl
    simp only [he,sum_add_distrib,ih,List.length_cons]
    by_cases hx : x = 0
    · simp [hx,pen]; ring
    linarith [uniform hx pen pen_sum]

theorem credits (xs : List (Track.Vec 7 α)) :
    12*support xs*Fintype.card (Track.Vec 7 α) ≤
      7*(∑ w, links (reward w) xs) + 12*live (front xs)*Fintype.card (Track.Vec 7 α) := by
  induction xs with
  | nil => simp [links,support]
  | cons x xs ih =>
    have e : support (x::xs) = live x + support xs := rfl
    rw [e,front]
    simp only [links,sum_add_distrib]
    by_cases hx : x = 0
    · rw [ite_eq_left hx,show live x = 0 by simp [hx,live],zero_add]
      omega
    rw [ite_eq_right hx,show live x = 1 by simp [hx,live]]
    by_cases hy : front xs = 0
    · rw [show live (front xs) = 0 by simp [hy,live]] at ih
      linarith [Nat.zero_le (∑ w, reward w x (front xs))]
    have := edge hx hy
    rw [show live (front xs) = 1 by simp [hy,live]] at ih
    linarith

theorem choose (xs : List (Track.Vec 7 α)) (ht : 1 < support xs) :
    ∃ w, (∃ x ∈ xs, dot w x ≠ 0) ∧
      7*(42*nominal w xs) + 12*support xs ≤ 7*(84*xs.length + links (reward w) xs) + 12 := by
  obtain ⟨w,hw⟩ : ∃ w, 7*(42*nominal w xs) + 12*support xs ≤
      7*(84*xs.length + links (reward w) xs) + 12 := by
    by_contra! h
    have hh := Finset.sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun w _ => h w)
    simp only [sum_add_distrib,← mul_sum,nominal_sum,sum_const,card_univ,smul_eq_mul] at hh
    have hl := credits xs
    have : live (front xs) ≤ 1 := by unfold live; split <;> omega
    linarith [Nat.mul_le_mul_right (Fintype.card (Track.Vec 7 α)) this]
  refine ⟨w,?_,hw⟩
  by_contra! he
  have vanish (l : List (Track.Vec 7 α)) (hz : ∀ x ∈ l, dot w x = 0) :
      nominal w l = 2*l.length ∧ links (reward w) l = 0 := by
    have hg : mag (0:R) = 0 := by decide
    induction l with
    | nil => simp [nominal,links]
    | cons x l ih =>
      have hh := ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))
      change pen (dot w x) + nominal w l = _ ∧ _
      simp [hz x (by simp),hh.1,pen,links,hh.2,reward,hit,matching,same,hg]
      omega
  obtain ⟨ha,hb⟩ := vanish xs he
  omega

omit [DecidableEq α] in
theorem split_reward (w : Track.Vec 7 α) (xs : List (Track.Vec 7 α)) :
    links (reward w) xs = 6*links (hit (dot w)) xs + 7*links (matching (dot w)) xs := by
  induction xs with
  | nil => simp [links]
  | cons x xs ih => rw [links,ih,links,links,reward]; ring

/-- Average three ordinary sweeps against one sweep using the repeat
estimate, charging one seventh of a tap per surviving column. -/
theorem dense (xs : List (Track.Vec 7 α)) (ht : 1 < support xs) (hd : 13*xs.length ≤ 200*support xs) :
    ∃ w, (∃ x ∈ xs, dot w x ≠ 0) ∧
      ∀ z, ∃ n t, Pass (dot w) 1 z xs n t ∧
        504*n + 72*t ≤ 1007*xs.length + 72*support xs + 400 := by
  obtain ⟨w,hw,hh⟩ := choose xs ht
  rw [split_reward] at hh
  refine ⟨w,hw,fun z => ?_⟩
  obtain ⟨a,ha,ha'⟩ := basic _ (dot_zero w) unit xs 1 (by decide) z
  obtain ⟨s,_,hs⟩ := smart _ (dot_zero w) xs
  obtain ⟨n,t,hb,hb',hc⟩ := hs 1 (by decide) z
  have cap : ∀ s, Seven.charge s (ix 1) ≤ 5 := by decide
  have := cap s
  have := savings _ (dot_zero w) xs
  unfold nominal at hh
  by_cases h : 504*((xs.map fun x => pen (dot w x)).sum) + 72*a ≤
      1007*xs.length+72*support xs+400
  · exact ⟨_,_,ha,h⟩
  exact ⟨_,_,hb,by omega⟩

end Field7

end Sweep

end UnitriangularModularDiameter.FixedModulus
