module

public import FixedModulusAsymptotics.Upper.Nine.Pivot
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
open scoped commutatorElement

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 9
local notation "idM" => (1 : SquareMatrix d 9)
/-! The free position r of a block is the first position of the next one.
With h² rows per block, fewer than h rows need the coarse estimate. -/

def fixedCost (h : ℕ) := 36*h + 9*h*overhead (h*h)

def bill (h t j : ℕ) :=
  ((22*h + 2916)*t + fixedCost h)*j + (2916*t*h)*min j h

private theorem next_bill {h t j n : ℕ} (hj : 0 < j) (_hh : 0 < h)
    (hn : 9*n*j ≤ (22*t+36)*j + 2916*t) :
    bill h t (j-1) + 9*h*(n + overhead (h*h)) ≤ bill h t j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold bill fixedCost
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  by_cases he : h ≤ j
  · rw [min_eq_right he,min_eq_right (by omega : h ≤ j+1)]
    have hb : 9*h*n ≤ (22*t+36)*h + 2916*t := by
      apply Nat.le_of_mul_le_mul_right _ hj
      have hl := Nat.mul_le_mul_right h hn
      have hu := Nat.mul_le_mul_left (2916*t) (show h ≤ j+1 by omega)
      linarith
    linarith
  rw [min_eq_left (by omega : j ≤ h),min_eq_left (by omega : j+1 ≤ h)]
  have hb : 9*n ≤ 22*t+36+2916*t := by
    apply Nat.le_of_mul_le_mul_right _ hj
    exact hn.trans (by rw [add_mul (22*t+36)]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hj) _)
  linarith [Nat.mul_le_mul_left h hb, Nat.zero_le (2916*t)]

theorem sweep (r : Fin d) (h : ℕ) (hh : 0 < h) (s : Finset I)
    (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val ≤ i.val+h*h) (hk : s.card ≤ h*h)
    (g : G) (hg : ∀ i, i < r.castSucc → i ∉ s → matrix g i = idM i) :
    ∃ (g' : G) (n : ℕ), Fixed r.val g' ∧ 9*h*n ≤ bill h (d-r.val-1) s.card ∧
      ∀ l, Cost g' l → Cost g (l+n) := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨g,0,fun j hj => hg j hj (by simp), by simp, fun _ h => h⟩
    obtain ⟨i,hi,g',n,hn,he,hj,hs'⟩ := pivot g r _ s hs hsub hk
    obtain ⟨g'',l,hf,hl,hcost⟩ := ih _ (Finset.erase_ssubset hi)
      (fun j hj => hsub j (mem_of_mem_erase hj)) ((card_le_card (erase_subset _ _)).trans hk)
      g' (by
        intro j hji hne
        by_cases e : j = i
        · exact e.symm ▸ he
        exact hj j hji e (hg j hji fun h => hne (mem_erase.mpr ⟨e,h⟩)))
    rw [card_erase_of_mem hi] at hl
    refine ⟨g'',l+(n+overhead (h*h)),hf,?_,?_⟩
    · rw [mul_add]
      exact (Nat.add_le_add_right hl _).trans (next_bill (card_pos.mpr hs) hh hn)
    intro k hcost'
    simpa only [add_assoc] using hs' _ (hcost k hcost')

private theorem short_block (k c : ℕ) (hk : c ≤ k) (hc : c ≤ d) (g : G)
    (hg : Fixed (d-c) g) : ∃ n, Cost g n ∧ n ≤ k*budget k*c := by
  induction c generalizing g with
  | zero =>
    have he : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      change matrix g i j = idM i j
      by_cases hi : i.val < d
      · rw [hg i hi]
      by_cases he : j = i
      · subst j; rw [matrix_diagonal, Matrix.one_apply_eq]
      rw [matrix_of_lt g (show j < i by omega), Matrix.one_apply_ne (Ne.symm he)]
    subst g
    exact ⟨0,trivialCost,by simp⟩
  | succ c ih =>
    let i : I := ⟨d-(c+1),by omega⟩
    obtain ⟨A,hc',hv,hf⟩ := adjust g i (idM i) (Ioi i) k (by
      intro j hj
      exact ⟨mem_Ioi.mp hj,by simp [i]; omega⟩)
    obtain ⟨n,hn,hb⟩ := ih (by omega) (by omega) (g*A) (by
      intro j hj
      by_cases h : j = i
      · subst j; funext l; rw [hv]
        split
        · rfl
        rename_i hl
        rcases lt_or_eq_of_le (le_of_not_gt (fun h => hl (mem_Ioi.mpr h))) with h|h
        · rw [matrix_of_lt _ h,Matrix.one_apply_ne h.ne.symm]
        subst l; rw [matrix_diagonal,Matrix.one_apply_eq]
      exact hf j h (hg j (by simp [Fin.ext_iff,i] at h; omega)))
    have hh := hn.mul hc'.inv
    rw [mul_inv_cancel_right] at hh
    refine ⟨_,hh,?_⟩
    rw [Nat.mul_succ]
    exact Nat.add_le_add hb (Nat.mul_le_mul_right _ (by simp [i]; omega))

def rate (h : ℕ) := 22*h+5832

def linear (h : ℕ) := 2*fixedCost h + 18*h*(h*h*budget (h*h))

private theorem total_step {h t n c l : ℕ} (hh : 0 < h) (he : c = t + 1 + h*h)
    (hn : 9*h*n ≤ bill h t (h*h))
    (hl : 18*h*l ≤ rate h*(t+1)^2 + linear h*(t+1)) :
    18*h*(l+n) ≤ rate h*c^2 + linear h*c := by
  have he' : min (h*h) h = h := min_eq_right (by nlinarith)
  rw [bill,he'] at hn
  rw [he]
  have hr : 9*h*n ≤ rate h*t*(h*h) + fixedCost h*(h*h) := by
    refine hn.trans_eq ?_
    unfold rate
    ring
  have hb : 2*fixedCost h*(h*h) ≤ linear h*(h*h) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  linarith [Nat.zero_le (rate h*(h*h)^2),Nat.zero_le (rate h*(h*h))]

theorem reduce (h : ℕ) (hh : 0 < h) (c : ℕ) (hc : c ≤ d) (g : G) (hg : Fixed (d-c) g) :
    ∃ n, Cost g n ∧ 18*h*n ≤ rate h*c^2 + linear h*c := by
  induction c using Nat.strong_induction_on generalizing g with
  | ind c ih =>
    by_cases hsmall : c ≤ h*h
    · obtain ⟨n,hn,hb⟩ := short_block _ _ hsmall hc g hg
      refine ⟨n,hn,?_⟩
      apply le_add_left
      unfold linear
      linarith [Nat.mul_le_mul_left (18*h) hb,Nat.zero_le (fixedCost h*c)]
    let r : Fin d := ⟨d-c+h*h, by omega⟩
    let a : I := ⟨d-c,by omega⟩
    let s := Ico a r.castSucc
    have hsize : s.card = h*h := by simp [s,r,a]
    have hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val ≤ i.val+h*h := by
      intro i hi
      obtain ⟨ha,hb⟩ := mem_Ico.mp hi
      exact ⟨hb,Nat.add_le_add_right (Fin.le_def.mp ha) _⟩
    obtain ⟨g',n,hf,hn,hcost⟩ := sweep r h hh s hsub hsize.le g (by
      intro i hi he
      exact hg i (Fin.lt_def.mp (lt_of_not_ge (fun h => he (mem_Ico.mpr ⟨h,hi⟩)))))
    rw [hsize] at hn
    have he : c = d-r.val-1 + 1 + h*h := by simp [r]; omega
    obtain ⟨l,hl,hb⟩ := ih (d-r.val-1+1) (by have : 0 < h*h := Nat.mul_pos hh hh; omega)
      (by omega) g' (by rwa [show d-(d-r.val-1+1) = r.val by omega])
    exact ⟨_,hcost l hl,total_step hh he hn hb⟩

end UnitriangularModularDiameter.FixedModulus.Nine
