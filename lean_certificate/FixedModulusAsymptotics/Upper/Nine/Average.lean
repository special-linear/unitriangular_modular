module

public import FixedModulusAsymptotics.Upper.Nine.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Nine

open Paths Binary

set_option autoImplicit false


open Finset

variable {I : Type} [Fintype I] [LinearOrder I]

def mix (s : Finset I) (i : I) (w x : I → R) : R :=
  x i + ∑ j ∈ s.filter (i < ·), w j * x j

def count (I : Type) [Fintype I] [DecidableEq I] := Fintype.card (I → R)

private theorem sum_bound {α : Type} [Fintype α] {f : α → ℕ} {a b : ℕ}
    (h : ∀ i, a * f i ≤ b) : a * (∑ i, f i) ≤ b * Fintype.card α := by
  rw [Finset.mul_sum]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem line (F : (I → R) → Pair)
    (h : ∀ w v t, F (w + (t : R) • v) = F w + t • F v)
    (P : Pair → ℕ) (v : I → R) :
    ∑ w, avg P (F v) (F w) = 9 * ∑ w, P (F w) := by
  unfold avg
  rw [Finset.sum_comm]
  have he (t : R) : ∑ w, P (F w + t • F v) = ∑ w, P (F w) := by
    exact Fintype.sum_equiv (Equiv.addRight (t • v)) _ _ fun w => congrArg P (h w v t).symm
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul, R,ZMod.card]

private theorem mean (F : (I → R) → Pair)
    (h : ∀ w v t, F (w + (t : R) • v) = F w + t • F v) :
    9 * ∑ w, price (F w) ≤ 44 * count I := by
  by_contra! hbad
  obtain ⟨v,hv⟩ : ∃ v, 44 < 9 * price (F v) := by
    by_contra! he
    exact hbad.not_ge (sum_bound he)
  rw [← line F h price v] at hbad
  obtain ⟨w,hw⟩ : ∃ w, 44 < avg price (F v) (F w) := by
    by_contra! he
    exact hbad.not_ge (by simpa [count] using
      (sum_bound (a := 1) (f := fun z => avg price (F v) (F z)) (by simpa using he)))
  have ht := sum_bound (a := 1) (b := 9*44)
    (f := fun z => avg (avg price (F v)) (F w) (F z))
    (fun z => by rw [one_mul]; exact finite_test _ hv _ hw _)
  rw [one_mul,line F h _ w] at ht
  unfold count at hbad
  omega

private theorem good (s : Finset I) (i : I) (x y : I → R)
    (h : ∃ j ∈ s, i < j ∧ (x j,y j) = (x i,y i)) :
    9 * (∑ w, price (mix s i w x,mix s i w y)) ≤ 44 * count I := by
  obtain ⟨j,hj,hij,hxy⟩ := h
  let L (w z : I → R) := ∑ k ∈ s.filter (i < ·), w k * z k
  let F (w : I → R) := (L w x,L w y)
  have he (w v : I → R) (t : R) : F (w + t • v) = F w + t • F v := by
    ext <;> simp [F,L,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  let e : I → R := fun k => if k = j then 1 else 0
  have he' : F e = (x i,y i) := by
    rw [← hxy]
    simp [F,L,e,ite_mul,hj,hij]
  have hh (w : I → R) : F (w+e) = (mix s i w x,mix s i w y) := by
    have := he w e 1
    rw [one_smul,one_smul,he',add_comm (F w)] at this
    exact this
  have ee : ∑ w, price (mix s i w x,mix s i w y) = ∑ w, price (F w) :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun w => congrArg price (hh w).symm
  rw [ee]
  exact mean F he

/-- At most 81 pivots have no later copy of a given pair of entries. At
every other pivot the affine translate is itself the linear image. -/
theorem pair_mean (s : Finset I) (x y : I → R) :
    9 * (∑ i ∈ s, ∑ w, price (mix s i w x,mix s i w y)) ≤
      (44*s.card + 81*72) * count I := by
  classical
  let bad (i : I) := ¬ ∃ j ∈ s, i < j ∧ (x j,y j) = (x i,y i)
  have hcard : (s.filter bad).card ≤ 81 := by
    have inj : Set.InjOn (fun i => (x i,y i)) ↑(s.filter bad) := by
      intro i hi j hj he
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with hl|hl|hl
      · exact (hi' ⟨j,hj,hl,he.symm⟩).elim
      · exact hl
      exact (hj' ⟨i,hi,hl,he⟩).elim
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp [Fintype.card_prod,R,ZMod.card])
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, (44 * count I + if bad i then 72 * count I else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : bad i
      · rw [ite_eq_left h]
        apply le_add_left
        unfold count
        apply sum_bound
        intro w
        have := cap (mix s i w x,mix s i w y)
        omega
      rw [ite_eq_right h,add_zero]
      exact good s i x y (not_not.mp h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        smul_eq_mul,smul_eq_mul]
      nlinarith [Nat.mul_le_mul_right (72 * count I) hcard]

def score : List R → ℕ
  | [] => 0
  | [_] => 4
  | a::b::l => price (a,b) + score l

theorem schedule (xs : List R) : ∃ n ≤ score xs, Chain 9 1 [1] xs n := by
  match xs with
  | [] => exact ⟨0,le_rfl,.nil⟩
  | [a] => exact last a
  | a::b::l =>
    obtain ⟨n,hn,hc⟩ := schedule l
    exact ⟨_,Nat.add_le_add_left hn _,prepend a b hc⟩

private theorem score_mean (s : Finset I) (xs : List (I → R)) :
    9 * (∑ i ∈ s, ∑ w, score (xs.map (mix s i w))) ≤
      ((22*xs.length+36)*s.card + 2916*xs.length) * count I := by
  match xs with
  | [] => simp [score]
  | [a] =>
    simp [score,count]
    apply le_trans _ (Nat.mul_le_mul_right _ (show 36*s.card ≤ 58*s.card+2916 by omega))
    exact le_of_eq (by ring)
  | a::b::l =>
    simp only [List.map_cons,score,Finset.sum_add_distrib,Nat.mul_add,List.length_cons]
    have h := add_le_add (pair_mean s a b) (score_mean s l)
    exact h.trans_eq (by ring)

theorem choose (s : Finset I) (hs : s.Nonempty) (xs : List (I → R)) :
    ∃ i ∈ s, ∃ (w : I → R) (n : ℕ), Chain 9 1 [1] (xs.map (mix s i w)) n ∧
      9*n*s.card ≤ (22*xs.length+36)*s.card + 2916*xs.length := by
  let f (z : I × (I → R)) := score (xs.map (mix s z.1 z.2))
  obtain ⟨⟨i,w⟩,hi,hmin⟩ := exists_min_image (s ×ˢ univ) f (hs.product univ_nonempty)
  obtain ⟨n,hn,hc⟩ := schedule (xs.map (mix s i w))
  refine ⟨i,(mem_product.mp hi).1,w,n,hc,?_⟩
  have hh : ∑ _ ∈ s ×ˢ (univ : Finset (I → R)), n ≤ ∑ z ∈ s ×ˢ univ, f z :=
    sum_le_sum fun z hz => hn.trans (hmin z hz)
  rw [sum_const,card_product,card_univ,smul_eq_mul,sum_product] at hh
  have h := (Nat.mul_le_mul_left 9 hh).trans (score_mean s xs)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < count I from Fintype.card_pos)
  exact le_trans (le_of_eq (by unfold count; ring)) h

end UnitriangularModularDiameter.FixedModulus.Nine
