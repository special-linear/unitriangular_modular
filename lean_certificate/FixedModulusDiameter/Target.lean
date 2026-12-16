module

public import FixedModulusDiameter.Potential
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Prod

/-! # The antidiagonal targets in Propositions 1 and 2 -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Pivots

set_option autoImplicit false
noncomputable section
open Classical
attribute [-simp] Fin.val_rev

variable {n : ℕ} {K : Type} [Field K]

theorem rev_val (i : Fin n) : i.rev.val = n-1-i.val := by
  simp [Fin.rev]; omega

theorem rev_lt {i : Fin n} (hi : i.rev.val < (n-1)/2) : i.rev < i := by
  rw [Fin.lt_def]
  rw [rev_val] at hi ⊢
  omega

def sample {R : Type} [Ring R] (a : R) : Mat n R :=
  Matrix.of fun i j => (1 : Mat n R) i j +
    if i.val < (n-1)/2 ∧ j = i.rev then a else 0

def eliminate (a : K) : Mat n K :=
  Matrix.of fun i j => (1 : Mat n K) i j -
    if i.rev.val < (n-1)/2 ∧ j = i.rev then a⁻¹ else 0

theorem sample_entry {R : Type} [Ring R] (a : R) {i j : Fin n} (h : j ≤ i) :
    sample a i j = (1 : Mat n R) i j := by
  have hn : ¬(i.val < (n-1)/2 ∧ j = i.rev) := by
    rintro ⟨hl, rfl⟩
    rw [Fin.le_def, rev_val] at h
    omega
  simp [sample, hn]

theorem reduce_entry {a : K} (ha : a ≠ 0) (i j : Fin n) :
    (eliminate (n := n) a * sample (n := n) a) i j =
      if i.rev.val < (n-1)/2 then -(a⁻¹) * (1 : Mat n K) i.rev j else sample a i j := by
  unfold eliminate
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ← Matrix.mul_apply, Matrix.one_mul]
  by_cases hi : i.rev.val < (n-1)/2
  · have hl := rev_lt hi
    have hh : ¬ i.val < (n-1)/2 := by rw [rev_val] at hi; omega
    simp [hi, ite_mul, sample, hh, Matrix.one_apply]
    by_cases hj : j = i
    · subst j; simp [hl.ne,ha]
    by_cases hr : i.rev = j <;> simp [hj,Ne.symm hj,hr]
  simp [hi]

theorem target_rev (i : Fin n) (h : i.val < (n-1)/2 ∨ i.rev.val < (n-1)/2) :
    target i = i.rev := by
  apply Fin.ext
  rw [rev_val] at h
  rw [target_val,ite_eq_left h, rev_val]

theorem target_fixed (i : Fin n) (h : ¬(i.val < (n-1)/2 ∨ i.rev.val < (n-1)/2)) :
    target i = i := by
  apply Fin.ext
  rw [rev_val] at h
  rw [target_val,ite_eq_right h]

theorem pivot_value {a : K} (ha : a ≠ 0) (i : Fin n) :
    (eliminate (n := n) a * sample (n := n) a) i (target i) =
      if i.rev.val < (n-1)/2 then -a⁻¹ else if i.val < (n-1)/2 then a else 1 := by
  rw [reduce_entry ha]
  by_cases hi : i.rev.val < (n-1)/2
  · rw [target_rev i (.inr hi)]
    simp [hi]
  by_cases hj : i.val < (n-1)/2
  · have hne : i ≠ i.rev := by simp only [Ne,Fin.ext_iff,rev_val]; omega
    simp [hi,hj,target_rev i (.inl hj),sample,hne]
  simp [hi,hj,target_fixed i (not_or.mpr ⟨hj,hi⟩),sample]

theorem initial {a : K} (ha : a ≠ 0) :
    Flag (n := n) (sample a) (eliminate a) target := by
  constructor
  · intro i
    have hn : ¬(i.rev.val < (n-1)/2 ∧ i = i.rev) :=
      fun h => (rev_lt h.1).ne h.2.symm
    simp [eliminate,hn]
  · intro i j hij
    have hn : ¬(i.rev.val < (n-1)/2 ∧ j = i.rev) := by
      rintro ⟨hl,rfl⟩
      exact (rev_lt hl).not_gt hij
    simp [eliminate,hn,hij.ne]
  · intro i j he
    have h := congrArg (fun z : Fin n => z.val) he
    rw [target_val,target_val] at h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro i
    rw [pivot_value ha]
    split_ifs <;> simp [ha]
  · intro i j hj
    rw [reduce_entry ha]
    by_cases hi : i.rev.val < (n-1)/2
    · rw [target_rev i (.inr hi)] at hj
      simp [hi,hj.ne]
    by_cases hl : i.val < (n-1)/2
    · rw [target_rev i (.inl hl)] at hj
      have h : i < j := by rw [Fin.lt_def,rev_val] at hj; omega
      simp [hi,sample,h.ne,hj.ne.symm]
    rw [target_fixed i (not_or.mpr ⟨hl,hi⟩)] at hj
    simp [hi,sample,hl,hj.ne]

theorem initial_clean (a : K) (k : ℕ) (hk : 2*k ≤ n) :
    Clean k (eliminate a : Mat n K) target := by
  rw [Clean]
  split
  · rename_i he
    refine ⟨rfl, ?_⟩
    intro i j hij
    have hn : ¬(i.rev.val < (n-1)/2 ∧ j = i.rev) := by
      rintro ⟨hl,rfl⟩
      unfold block at hij
      rw [rev_val] at hij hl
      split_ifs at hij <;> omega
    simp [eliminate,hn]
  rename_i hne
  constructor
  · intro i
    unfold block
    rw [target_val]
    split_ifs <;> omega
  intro i j hij
  have hne' : i ≠ j := by intro h; subst j; omega
  have hn : ¬(i.rev.val < (n-1)/2 ∧ j = i.rev) := by
    rintro ⟨hl,rfl⟩
    unfold block at hij
    rw [rev_val] at hij hl
    split_ifs at hij <;> omega
  simp [eliminate,hn,hne']

private theorem pair_count (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0 : ℕ) = n.choose 2 := by
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
  have hs := Finset.sum_boole (R := ℕ) (fun x : Fin n × Fin n => x.1 < x.2)
    (Finset.univ ×ˢ Finset.univ)
  rw [Finset.sum_product,h] at hs
  simpa using hs

private theorem invs_target (hn : 3 ≤ n) :
    invs (target (n := n)) + (if 2*(n/2) = n then 1 else 0) = n.choose 2 := by
  let a : Fin n := ⟨n/2-1, by omega⟩
  let b : Fin n := ⟨n/2, by omega⟩
  have h (i j : Fin n) : (if i < j ∧ target j < target i then 1 else 0 : ℕ) +
      (if i = a then if j = b then (if 2*(n/2) = n then 1 else 0) else 0 else 0) =
      if i < j then 1 else 0 := by
    by_cases hij : i < j
    · simp only [hij,target_order hij, true_and, ↓reduceIte, Fin.ext_iff, a, b]
      split_ifs <;> omega
    simp only [hij,false_and, ↓reduceIte, Fin.ext_iff,a,b]
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pair_count] at hs
  exact hs

private theorem debt_target (hn : 3 ≤ n) (a : K) :
    debt (eliminate a : Mat n K) target = n/2 + (if 2*(n/2) = n then 1 else 0) := by
  let j : Fin (n/2) := ⟨n/2-1, by omega⟩
  have h (i : Fin (n/2)) :
      (if Clean (i.val+1) (eliminate a : Mat n K) target then
      (if 2*(i.val+1) = n then 2 else 1) else 0 : ℕ) =
      1 + (if i = j then (if 2*(n/2) = n then 1 else 0) else 0) := by
    rw [ite_eq_left (initial_clean a _ (by omega))]
    simp only [Fin.ext_iff, j]
    split_ifs <;> omega
  unfold debt
  simp_rw [h]
  simp [Finset.sum_add_distrib]

private theorem half_sum (n : ℕ) :
    (∑ i : Fin n, if i.val < (n-1)/2 then 1 else 0 : ℕ) = (n-1)/2 := by
  let f : Fin ((n-1)/2) → Fin n := fun i => ⟨i.val, by omega⟩
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter (fun i : Fin n => i.val < (n-1)/2)) = Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi => ⟨⟨i.val,hi⟩, rfl⟩, by rintro ⟨j,rfl⟩; exact j.isLt⟩
  rw [h, Finset.card_image_of_injective _ (show Function.Injective f from
    fun _ _ he => Fin.ext (congrArg (fun z : Fin n => z.val) he)), Finset.card_univ, Fintype.card_fin, Nat.cast_id]

theorem initial_cost (hn : 3 ≤ n) (a : K) :
    potential (sample a : Mat n K) (eliminate a) target =
      2 * (n.choose 2 + n/2) + marked (sample a : Mat n K) (eliminate a) target := by
  rw [potential, debt_target hn]
  have := invs_target hn
  omega

theorem initial_marks {a : K} (ha : a ≠ 0) (hp : a ≠ 1) (hm : a ≠ -1) :
    marked (sample a : Mat n K) (eliminate a) target = 2 * ((n-1)/2) := by
  have aux (i : Fin n) : unusual ((eliminate (n := n) a * sample (n := n) a) i (target i)) =
      (if i.val < (n-1)/2 then 1 else 0) + (if i.rev.val < (n-1)/2 then 1 else 0) := by
    rw [pivot_value ha]
    by_cases h : i.rev.val < (n-1)/2
    · have h' : ¬ i.val < (n-1)/2 := by rw [rev_val] at h; omega
      have hi : a⁻¹ ≠ -1 := fun he => hm (by simpa using congrArg Inv.inv he)
      simp [h,h',unusual,neg_eq_iff_eq_neg,hp,hi]
    by_cases h' : i.val < (n-1)/2 <;> simp [h,h',unusual,hp,hm]
  unfold marked
  simp_rw [aux]
  have hh : (∑ i : Fin n, if i.rev.val < (n-1)/2 then 1 else 0 : ℕ) = (n-1)/2 :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin n => if i.val < (n-1)/2 then 1 else (0 : ℕ))).trans
      (half_sum n)
  rw [Finset.sum_add_distrib, half_sum, hh, two_mul]

end

end UnitriangularModularDiameter.FixedModulus.Pivots
