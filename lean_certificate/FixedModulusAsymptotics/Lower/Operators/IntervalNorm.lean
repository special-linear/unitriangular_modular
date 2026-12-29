module

public import FixedModulusAsymptotics.Lower.Operators.Amplitude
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

noncomputable section

set_option maxHeartbeats 600000


variable {n j : ℕ} {l : Row} {M : Op} {H : ℝ → ℝ → ℝ} {b : ℝ}

def Prefix (n : ℕ) (M : Op) :=
  ∀ (l : Row), l.length = n → ∀ u (f : V), M f (l ++ u) = M (fun k => f (k++u)) l

theorem W_prefix (p : Data) (n : ℕ) : Prefix n (W p n) := by
  induction n with
  | zero => intro l hl u f; rfl
  | succ n ih =>
    intro l hl u f
    apply W_unique p n (g := fun w => W p (n+1) f (w++u))
    intro k hk
    have hh := hk.length_eq.trans hl
    cases k with
    | nil => simp at hh
    | cons a k =>
      simp only [List.length_cons,Nat.succ.injEq] at hh
      rw [W_eq p n f (a::k ++ u)]
      simp only [List.cons_append,tail_cons,ih k hh]
      congr 1
      by_cases hn : n = 0
      · rw [hn]; rfl
      apply W_local
      intro w hw
      have hw' := hw.length_eq.trans hh
      cases w with
      | nil => simp at hw'; omega
      | cons x w => simp

theorem T_prefix (p : Data) (n : ℕ) : Prefix n (T p n) := by
  induction n with
  | zero => intro l hl u f; rfl
  | succ n ih =>
    intro l hl u f
    rw [T_eq,T_eq,W_prefix p _ l hl]
    apply W_local
    intro k hk
    have hh := hk.length_eq.trans hl
    cases k with
    | nil => simp at hh
    | cons a k =>
      simp only [List.length_cons,Nat.succ.injEq] at hh
      simp only [List.cons_append,tail_cons,ih k hh]

theorem Test.left (h : Test n M H) (hp : Prefix n M) (hj : n ≤ j) : Test j M H := by
  intro l hl hd f
  let S := (orbit l).image (List.drop n)
  rw [← sum_fiberwise_of_maps_to (t := S) (g := List.drop n)
    (fun x hx => mem_image_of_mem _ hx)]
  refine sum_nonpos fun u hu => ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  have he := mem_orbit.mp hv
  have hn : (v.take n).length = n := by simp [he.length_eq,hl,hj]
  have ht := h (v.take n) hn (he.nodup_iff.mpr hd).take (fun k => f (k++v.drop n))
  refine le_trans (le_of_eq ?_) ht
  apply sum_bij' (fun k _ => k.take n) (fun k _ => k ++ v.drop n)
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    exact mem_orbit.mpr (((mem_orbit.mp h1).trans he.symm).take (by rw [h2]))
  · intro k hk
    have ht := mem_orbit.mp hk
    refine mem_filter.mpr ⟨mem_orbit.mpr ((ht.append_right _).trans ?_),?_⟩
    · rwa [List.take_append_drop]
    · rw [← ht.length_eq.trans hn,List.drop_left]
  · intro k hk
    rw [← (mem_filter.mp hk).2,List.take_append_drop]
  · intro k hk
    have hh := (mem_orbit.mp hk).length_eq.trans hn
    rw [← hh,List.take_left]
  intro k hk
  have hn' : (k.take n).length = n := by
    simp [(mem_orbit.mp (mem_filter.mp hk).1).length_eq,hl,hj]
  rw [← (mem_filter.mp hk).2,List.take_append_drop,← hp _ hn',List.take_append_drop]

theorem Test.tail (h : Test n M H) : Test (n+1) (tailOp M) H := by
  intro l hl hd f
  let S := (orbit l).image (List.take 1)
  rw [← sum_fiberwise_of_maps_to (t := S) (g := List.take 1)
    (fun x hx => mem_image_of_mem _ hx)]
  refine sum_nonpos fun u hu => ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  have he := mem_orbit.mp hv
  have hn := he.length_eq.trans hl
  cases v with
  | nil => simp at hn
  | cons a v =>
    simp only [List.length_cons,Nat.succ.injEq] at hn
    have ht := h v hn (List.nodup_cons.mp (he.nodup_iff.mpr hd)).2 (fun k => f (a::k))
    refine le_trans (le_of_eq ?_) ht
    apply sum_bij' (fun k _ => k.tail) (fun k _ => a::k)
    · intro k hk
      obtain ⟨h1,h2⟩ := mem_filter.mp hk
      cases k with
      | nil => simp at h2
      | cons b k =>
        simp at h2; subst b
        exact mem_orbit.mpr (((mem_orbit.mp h1).trans he.symm).cons_inv)
    · intro k hk
      exact mem_filter.mpr ⟨mem_orbit.mpr (((mem_orbit.mp hk).cons a).trans he),rfl⟩
    · intro k hk
      have hh := (mem_filter.mp hk).2
      cases k <;> simp_all only [List.take_succ_cons,List.take_zero,List.take_nil,
        List.cons.injEq,and_true,List.tail_cons,reduceCtorEq]
    · intros; rfl
    intro k hk
    have hh := (mem_filter.mp hk).2
    cases k with
    | nil => simp at hh
    | cons b k => simp at hh; subst b; rfl

theorem Bound.shift (h : Bound n M b) (hb : 0 ≤ b) (j : ℕ) :
    Bound (n+j) (Path.shift j M) b := by
  rw [bound_test hb] at h ⊢
  induction j with
  | zero => exact h
  | succ j ih => exact ih.tail

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
