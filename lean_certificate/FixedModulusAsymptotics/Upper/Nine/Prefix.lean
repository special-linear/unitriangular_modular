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
open scoped commutatorElement

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 9
local notation "idM" => (1 : SquareMatrix d 9)

def budget : ℕ → ℕ
  | 0 => 10
  | n+1 => 2 * budget n + 10

theorem jump (i j : I) (h : i < j) (v : R) (k : ℕ) (hk : j.val ≤ i.val+k) :
    Cost (rootElement ⟨(i,j),h⟩ v) (budget k) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    obtain ⟨l,rfl⟩ : ∃ l : Fin d, l.succ = j :=
      ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
    have hs : l.castSucc < l.succ := by simp [Fin.lt_def]
    by_cases he : i = l.castSucc
    · subst i
      have hh := costX (m := 9) l (v.val : ℤ)
      unfold X generator at hh
      rw [← rootElement_one_zpow,Int.cast_natCast,ZMod.natCast_zmod_val] at hh
      apply hh.weaken
      simp only [budget,Int.natAbs_natCast]
      have h9 := v.val_lt
      omega
    have eq : l.succ.val = l.castSucc.val + 1 := rfl
    have he' : i < l.castSucc := by omega
    have hc := ih _ he' (by omega)
    have hg : Cost (generator 9 l) 1 := by simpa [X] using costX (m := 9) l 1
    have hh := ((hc.mul hg).mul hc.inv).mul hg.inv
    have hx := rootElement_commutator he' hs v (1 : R)
    rw [commutatorElement_def,mul_one] at hx
    rw [← hx]
    exact hh.weaken (by rw [budget]; omega)

theorem combine (g : G) (i : I) (w : I → R) (s : Finset I) (k : ℕ)
    (hs : ∀ j ∈ s, i < j ∧ j.val ≤ i.val+k) :
    ∃ A : G, Cost A (s.card * budget k) ∧
      (∀ j, matrix (A*g) i j = matrix g i j + ∑ l ∈ s, w l * matrix g l j) ∧
      ∀ l, l ≠ i → matrix (A*g) l = matrix g l := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa using (trivialCost (m := 9) (d := d)),by simp,by simp⟩
  | @insert l s hl ih =>
    obtain ⟨A,hc,hv,hf⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨h,hh⟩ := hs l (mem_insert_self ..)
    let X : G := rootElement ⟨(i,l),h⟩ (w l)
    refine ⟨X*A,(jump i l h (w l) k hh).mul hc |>.weaken (by
      rw [card_insert_of_notMem hl, Nat.add_mul,one_mul,add_comm]),?_,?_⟩
    · intro j
      rw [mul_assoc]
      change (Matrix.transvection i l (w l) * matrix (A*g)) i j = _
      rw [Matrix.transvection_mul_apply_same,hv,hf _ h.ne.symm,sum_insert hl]
      ring
    intro b hb
    funext j
    rw [mul_assoc]
    change (Matrix.transvection i l (w l) * matrix (A*g)) b j = _
    rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hb,hf _ hb]

theorem adjust (g : G) (i : I) (w : I → R) (s : Finset I) (k : ℕ)
    (hs : ∀ j ∈ s, i < j ∧ j.val ≤ i.val+k) :
    ∃ A : G, Cost A (s.card * budget k) ∧
      (∀ j, matrix (g*A) i j = if j ∈ s then w j else matrix g i j) ∧
      ∀ l, l ≠ i → matrix g l = idM l → matrix (g*A) l = idM l := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa using (trivialCost (m := 9) (d := d)),by simp,by simp⟩
  | @insert l s hl ih =>
    obtain ⟨A,hc,hv,hf⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    obtain ⟨h,hh⟩ := hs l (mem_insert_self ..)
    let z := w l - matrix (g*A) i l
    let X : G := rootElement ⟨(i,l),h⟩ z
    refine ⟨A*X,(hc.mul (jump i l h z k hh)).weaken (by
      rw [card_insert_of_notMem hl,Nat.add_mul,one_mul]),?_,?_⟩
    · intro j
      rw [← mul_assoc]
      change (matrix (g*A) * Matrix.transvection i l z) i j = _
      by_cases hj : j = l
      · subst j
        rw [Matrix.mul_transvection_apply_same,matrix_diagonal]
        simp [z]
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj,hv]
      simp [hj]
    intro b hb he
    funext j
    rw [← mul_assoc]
    change (matrix (g*A) * Matrix.transvection i l z) b j = _
    by_cases hj : j = l
    · subst j
      rw [Matrix.mul_transvection_apply_same,hf _ hb he,Matrix.one_apply_ne hb,mul_zero,add_zero]
    rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj,hf _ hb he]

end UnitriangularModularDiameter.FixedModulus.Nine
