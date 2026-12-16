module

public import UnitriangularModularDiameter.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Rightmost pivots of initial row spaces, §3 -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Pivots

set_option autoImplicit false

variable {n : ℕ} {K : Type} [Field K]

abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

/-- B records the addition of earlier rows to each row. The pivot of
row i of BA is the new last nonzero coordinate in the i-th flag space. -/
structure Flag (A B : Mat n K) (π : Fin n → Fin n) : Prop where
  diag : ∀ i, B i i = 1
  lower : ∀ i j, i < j → B i j = 0
  inj : Function.Injective π
  pivot : ∀ i, (B * A) i (π i) ≠ 0
  right : ∀ i j, π i < j → (B * A) i j = 0

variable {A B : Mat n K} {π : Fin n → Fin n} {x y : Fin n} {e : K}

def delta (B : Mat n K) (x y : Fin n) (e : K) := 1 + e * B y x

def Exchanges (B : Mat n K) (π : Fin n → Fin n) (x y : Fin n) (e : K) : Prop :=
  π x < π y ∨ delta B x y e = 0

noncomputable section
open Classical

def nextPerm (B : Mat n K) (π : Fin n → Fin n) (x y : Fin n) (e : K) :=
  if Exchanges B π x y e then π ∘ Equiv.swap x y else π

/-- Renormalize the two affected rows after removing the first letter. -/
def mix (B : Mat n K) (π : Fin n → Fin n) (x y : Fin n) (e : K) (M : Mat n K) : Mat n K :=
  Matrix.of fun i j =>
    if i = x then delta B x y e * M x j - e * M y j
    else if i = y then
      if Exchanges B π x y e then e * M x j else (delta B x y e)⁻¹ * M y j
    else M i j

def update (B : Mat n K) (π : Fin n → Fin n) (x y : Fin n) (e : K) :=
  mix B π x y e (B * Matrix.transvection x y e)

theorem mix_apply (M : Mat n K) (i j : Fin n) :
    mix B π x y e M i j =
      if i = x then delta B x y e * M x j - e * M y j
      else if i = y then
        if Exchanges B π x y e then e * M x j else (delta B x y e)⁻¹ * M y j
      else M i j := rfl

theorem mix_mul (M N : Mat n K) :
    mix B π x y e M * N = mix B π x y e (M * N) := by
  ext i j
  by_cases h : i = x
  · simp only [Matrix.mul_apply, mix_apply, h, ↓reduceIte, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, Finset.mul_sum]
  by_cases h' : i = y
  · subst i
    by_cases s : Exchanges B π x y e <;>
      simp only [Matrix.mul_apply, mix_apply, h, s, ↓reduceIte, mul_assoc, Finset.mul_sum]
  simp only [Matrix.mul_apply, mix_apply, h, h', ↓reduceIte]

theorem update_apply (i j : Fin n) :
    update B π x y e i j =
      let f := fun a => if j = y then B a y + e * B a x else B a j
      if i = x then delta B x y e * f x - e * f y
      else if i = y then
        if Exchanges B π x y e then e * f x else (delta B x y e)⁻¹ * f y
      else f i := by
  have h (a : Fin n) : (B * Matrix.transvection x y e) a j =
      if j = y then B a y + e * B a x else B a j := by
    split
    · subst j; rw [Matrix.mul_transvection_apply_same]
    · rename_i h
      exact Matrix.mul_transvection_apply_of_ne x y a j h e B
  simp only [update, mix_apply, h]

theorem step (h : Flag (Matrix.transvection x y e * A) B π)
    (adj : x.val + 1 = y.val) (he : e * e = 1) :
    Flag A (update B π x y e) (nextPerm B π x y e) := by
  have hxy : x < y := by omega
  have hne := hxy.ne
  have hev : e ≠ 0 := by intro hz; simp [hz] at he
  have hn : π x ≠ π y := h.inj.ne hne
  have ht : update B π x y e * A = mix B π x y e (B * (Matrix.transvection x y e * A)) := by
    rw [update, mix_mul, Matrix.mul_assoc]
  constructor
  · intro i
    rw [update_apply]
    by_cases hi : i = x
    · subst i; simp [hne, h.diag, delta]
    by_cases hj : i = y
    · subst i
      simp only [hne.symm, ↓reduceIte, h.diag, h.lower _ _ hxy, zero_add, mul_one]
      split
      · exact he
      · rename_i hn
        exact inv_mul_cancel₀ (show delta B x y e ≠ 0 from fun hz => hn (.inr hz))
    simp [hi, hj, h.diag]
  · intro i j hij
    rw [update_apply]
    by_cases hi : i = x
    · subst i
      by_cases hj : j = y
      · subst j
        simp [h.diag, h.lower _ _ hxy, delta]; ring
      have hy : y < j := by omega
      simp [hj, h.lower _ _ hij, h.lower _ _ hy]
    by_cases hi' : i = y
    · subst i
      simp [hne.symm, hij.ne.symm, h.lower _ _ hij, h.lower _ _ (hxy.trans hij)]
    by_cases hj : j = y
    · subst j
      simp [hi, hi', h.lower _ _ hij, h.lower i x (by omega)]
    simp [hi, hi', hj, h.lower _ _ hij]
  · unfold nextPerm
    split
    · exact h.inj.comp (Equiv.swap x y).injective
    exact h.inj
  · intro i
    rw [ht, mix_apply]
    by_cases hi : i = x
    · subst i
      by_cases hs : Exchanges B π x y e
      · simp only [nextPerm, hs, ↓reduceIte, Function.comp_apply, Equiv.swap_apply_left]
        have hz : delta B x y e * (B * (Matrix.transvection x y e * A)) x (π y) = 0 := by
          rcases hs with hl | hz
          · rw [h.right _ _ hl, mul_zero]
          rw [hz, zero_mul]
        rw [hz, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero hev (h.pivot y))
      simp only [Exchanges, not_or] at hs
      simp [nextPerm, Exchanges, hs.1, hs.2, h.right _ _ (lt_of_le_of_ne (le_of_not_gt hs.1) hn.symm),
        h.pivot]
    by_cases hj : i = y
    · subst i
      by_cases hs : Exchanges B π x y e
      · simp [nextPerm, hs, hne.symm, h.pivot, hev]
      have hd : delta B x y e ≠ 0 := fun hz => hs (.inr hz)
      simp [nextPerm, hs, hne.symm, hd, h.pivot]
    by_cases hs : Exchanges B π x y e <;>
      simp [nextPerm, hs, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj, h.pivot]
  · intro i j hj
    rw [ht, mix_apply]
    by_cases hi : i = x
    · subst i
      by_cases hs : Exchanges B π x y e
      · simp [nextPerm, hs] at hj
        simp only [↓reduceIte, h.right _ _ hj, mul_zero, sub_zero]
        rcases hs with hl | hz
        · rw [h.right _ _ (hl.trans hj), mul_zero]
        rw [hz, zero_mul]
      simp [nextPerm, hs] at hj
      have hy : π y ≤ π x := le_of_not_gt (fun hl => hs (.inl hl))
      simp [h.right _ _ hj, h.right _ _ (hy.trans_lt hj)]
    by_cases hi' : i = y
    · subst i
      by_cases hs : Exchanges B π x y e <;> simp [nextPerm, hs] at hj <;>
        simp [hne.symm, hs, h.right _ _ hj]
    by_cases hs : Exchanges B π x y e <;>
      simp [nextPerm, hs, Equiv.swap_apply_of_ne_of_ne hi hi'] at hj <;>
      simp [hi, hi', h.right _ _ hj]

def invs (π : Fin n → Fin n) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ π j < π i then 1 else 0

private theorem swap_order (adj : x.val + 1 = y.val) (i j : Fin n)
    (h : ¬(i = x ∧ j = y)) (h' : ¬(i = y ∧ j = x)) :
    Equiv.swap x y i < Equiv.swap x y j ↔ i < j := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem invs_swap (adj : x.val + 1 = y.val) (π : Fin n → Fin n) :
    invs (π ∘ Equiv.swap x y) + (if π y < π x then 1 else 0) =
      invs π + (if π x < π y then 1 else 0) := by
  let s := Equiv.swap x y
  let f (p : Fin n → Fin n) (i j : Fin n) : ℕ := if i < j ∧ p j < p i then 1 else 0
  have e : invs (π ∘ s) = ∑ i, ∑ j, f (π ∘ s) (s i) (s j) := by
    unfold invs
    simp only [Equiv.sum_comp s]
    exact (Equiv.sum_comp s (fun i => ∑ j, f (π ∘ s) i j)).symm
  have h (i j : Fin n) :
      f (π ∘ s) (s i) (s j) + (if i = x then if j = y then
        (if π y < π x then 1 else 0) else 0 else 0) =
      f π i j + (if i = y then if j = x then
        (if π x < π y then 1 else 0) else 0 else 0) := by
    have hl : x < y := by omega
    by_cases hp : i = x ∧ j = y
    · obtain ⟨rfl,rfl⟩ := hp
      simp [f,s,hl,hl.ne,hl.not_gt]
    by_cases hq : i = y ∧ j = x
    · obtain ⟨rfl,rfl⟩ := hq
      simp [f,s,hl,hl.ne.symm,hl.not_gt]
    simp only [f,s,Function.comp_apply, Equiv.swap_apply_self, swap_order adj i j hp hq]
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
  rw [← e] at hs
  exact hs

def unusual (a : K) : ℕ := if a = 1 ∨ a = -1 then 0 else 1

def marked (A B : Mat n K) (π : Fin n → Fin n) : ℕ :=
  ∑ i, unusual ((B * A) i (π i))

theorem usual_sign (a : K) (he : e * e = 1) :
    unusual (e * a) = unusual a := by
  rcases sq_eq_one_iff.mp (by rw [sq,he] : e ^ 2 = 1) with rfl | rfl
  · simp
  simp [unusual, neg_eq_iff_eq_neg, or_comm]

theorem marks_exchange (h : Flag (Matrix.transvection x y e * A) B π)
    (adj : x.val + 1 = y.val) (he : e * e = 1) (hs : Exchanges B π x y e) :
    marked A (update B π x y e) (nextPerm B π x y e) =
      marked (Matrix.transvection x y e * A) B π := by
  have hne : y ≠ x := by omega
  unfold marked
  rw [← Equiv.sum_comp (Equiv.swap x y)
    (fun i => unusual ((B * (Matrix.transvection x y e * A)) i (π i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [update, mix_mul, Matrix.mul_assoc, mix_apply, nextPerm, ite_eq_left hs]
  by_cases hi : i = x
  · subst i
    have hz : delta B x y e * (B * (Matrix.transvection x y e * A)) x (π y) = 0 := by
      rcases hs with hl | hz
      · rw [h.right _ _ hl, mul_zero]
      rw [hz, zero_mul]
    simp only [Function.comp_apply, Equiv.swap_apply_left, ↓reduceIte, hz, zero_sub, ← neg_mul]
    exact usual_sign _ (by simpa using he : (-e) * (-e) = 1)
  by_cases hj : i = y
  · subst i
    simp only [Function.comp_apply, Equiv.swap_apply_right, hne, hs, ↓reduceIte]
    exact usual_sign _ he
  simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem marks_still (h : Flag (Matrix.transvection x y e * A) B π)
    (adj : x.val + 1 = y.val) (hs : ¬ Exchanges B π x y e) :
    marked (Matrix.transvection x y e * A) B π ≤ marked A (update B π x y e) (nextPerm B π x y e)
      + (if B y x = 0 then 0 else 2) := by
  let c : ℕ := if B y x = 0 then 0 else 1
  have hn : y ≠ x := by omega
  have hl : π y < π x :=
    lt_of_le_of_ne (le_of_not_gt fun h => hs (.inl h)) (h.inj.ne hn)
  have heq : (if B y x = 0 then 0 else 2) =
      ∑ i : Fin n, ((if i = x then c else 0) + (if i = y then c else 0)) := by
    simp [Finset.sum_add_distrib, c]; split <;> decide
  unfold marked
  rw [heq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [update, mix_mul, Matrix.mul_assoc, mix_apply, nextPerm, ite_eq_right hs]
  by_cases hi : i = x
  · subst i
    by_cases hz : B y x = 0
    · simp [c,delta,hz,h.right _ _ hl]
    simp [c,hz,unusual,Ne.symm hn]
    split_ifs <;> omega
  by_cases hj : i = y
  · subst i
    by_cases hz : B y x = 0
    · simp [c,delta,hz,hs,hn]
    simp [c,hz,unusual,hn]
    split_ifs <;> omega
  simp [hi,hj]

end

end UnitriangularModularDiameter.FixedModulus.Pivots
