module

public import FixedModulusAsymptotics.Lower.Counting.Greedy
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

open Pivots Finset


variable {n : ℕ} {K : Type} [Field K]

local notation "I" => Fin n
local notation "Aₙ" => Mat n K


def cells (π : State n) := (univ : Finset (I × I)).filter
  (fun t => t.1 = t.2 ∨ t.1 < t.2 ∧ π t.2 < π t.1)

theorem cell_count (π : State n) : (cells π).card = n + invs π := by
  let v (i j : I) := if i < j ∧ π j < π i then 1 else 0
  have hh (i j : I) :
      (if i = j ∨ i < j ∧ π j < π i then 1 else 0) = (if i = j then 1 else 0) + v i j := by
    unfold v; split_ifs <;> omega
  rw [cells,card_filter,Fintype.sum_prod_type]
  simp only [hh,sum_add_distrib]
  simp [invs,v]

structure Normal (A B : Aₙ) (π : State n) : Prop where
  diag : ∀ i, B i i = 1
  lo : ∀ i j, i < j → B i j = 0
  zero : ∀ i j, (i,j) ∉ cells π → (B*A) i (π j) = 0

def row (x : I → K) (A : Aₙ) := Matrix.vecMul x A

/-- Eliminate earlier pivot columns in decreasing order. The diagonal
coefficient stays one, so there is no need to divide the new pivot. -/
theorem normal_row {A B : Aₙ} {π : State n} (h : Pivots.Flag A B π) (i : I) (k : ℕ) :
    ∃ x : I → K, x i = 1 ∧ (∀ j, i < j → x j = 0) ∧
      (∀ j, π i < j → row x A j = 0) ∧
      ∀ l, l < i → n ≤ (π l).val+k → row x A (π l) = 0 := by
  induction k with
  | zero => exact ⟨B i,h.diag _,h.lower _,h.right _,fun l _ hl => by omega⟩
  | succ k ih =>
    obtain ⟨x,hi,hx,hr,hz⟩ := ih
    by_cases he : ∃ l : I, l < i ∧ (π l).val+k+1 = n ∧ π l < π i
    · obtain ⟨l,hl,he,hpi⟩ := he
      let a := row x A (π l) / (B*A) l (π l)
      have hh (j : I) : row (x-a • B l) A j = row x A j - a * (B*A) l j := by
        change ((A.vecMulLinear (x-a • B l)) j) = _
        rw [map_sub,map_smul]; rfl
      refine ⟨x-a • B l,?_,?_,?_,?_⟩
      · simp [hi,h.lower _ _ hl]
      · intro j hj; simp [hx _ hj,h.lower _ _ (hl.trans hj)]
      · intro j hj; rw [hh,hr _ hj,h.right _ _ (hpi.trans hj),mul_zero,sub_zero]
      intro t ht hv
      rw [hh]
      by_cases hl' : l = t
      · subst t
        rw [show a * (B*A) l (π l) = row x A (π l) from div_mul_cancel₀ _ (h.pivot _),sub_self]
      have hne := h.inj.ne hl'
      rw [hz t ht (by omega),h.right _ _ (show π l < π t by omega),mul_zero,sub_zero]
    refine ⟨x,hi,hx,hr,?_⟩
    intro l hl hh
    by_cases hk : n ≤ (π l).val+k
    · exact hz _ hl hk
    have := h.inj.ne hl.ne
    exact hr _ (by by_contra hn; exact he ⟨l,hl,by omega,by omega⟩)

theorem normalize {A B : Aₙ} {π : State n} (h : Pivots.Flag A B π) :
    ∃ D, Normal A D π := by
  choose x hd hl hr hz using (fun i => normal_row h i n)
  refine ⟨Matrix.of x,hd,hl,?_⟩
  intro i j hh
  simp [cells] at hh
  rcases lt_or_gt_of_ne hh.1 with h'|h'
  · exact hr _ _ (lt_of_le_of_ne (hh.2 h') (h.inj.ne h'.ne))
  exact hz _ _ h' (by omega)

def Upper (A : Aₙ) := (∀ i, A i i = 1) ∧ ∀ i j, j < i → A i j = 0

theorem unique {A B C D : Aₙ} {π : State n} (ha : Upper A) (hc : Upper C)
    (hb : Normal A B π) (hd : Normal C D π) (he : B*A = D*C) : A = C := by
  have aux (i : I) (h : ∀ l < i, A l = C l) : A i = C i := by
    have split (X Y : Aₙ) (hy : Normal X Y π) (j : I) :
        (Y*X) i j = X i j + ∑ l ∈ Iio i, Y i l * X l j := by
      rw [Matrix.mul_apply,← sum_subset (subset_univ (Iic i))
        (by intro l _ hl; rw [hy.lo _ _ (by simpa using hl),zero_mul]),
        show Iic i = insert i (Iio i) by ext; simp,
        sum_insert (by simp),hy.diag,one_mul]
    have key (j : I) : A i j + ∑ l ∈ Iio i, B i l*A l j =
        C i j + ∑ l ∈ Iio i, D i l*A l j := by
      rw [← split A B hb,he,split C D hd]
      exact congrArg (_+·) (sum_congr rfl fun l hl => by rw [h _ (mem_Iio.mp hl)])
    have eq (l : I) (hl : l < i) : B i l = D i l := by
      induction l using WellFoundedLT.induction with
      | ind l ih =>
        have aux (Y : Aₙ) : ∑ t ∈ Iio i, Y i t*A t l =
            Y i l + ∑ t ∈ Iio l, Y i t*A t l := by
          rw [← sum_subset (show Iic l ⊆ Iio i from fun t ht =>
            mem_Iio.mpr ((mem_Iic.mp ht).trans_lt hl))
            (by intro t _ ht; rw [ha.2 _ _ (by simpa using ht),mul_zero]),
            show Iic l = insert l (Iio l) by ext; simp,
            sum_insert (by simp),ha.1,mul_one]
        have e := key l
        rw [ha.2 _ _ hl,hc.2 _ _ hl,zero_add,zero_add,aux,aux] at e
        have hx : ∑ t ∈ Iio l, B i t*A t l = ∑ t ∈ Iio l, D i t*A t l :=
          sum_congr rfl fun t ht => by
            have hh := mem_Iio.mp ht
            rw [ih t hh (hh.trans hl)]
        rw [hx] at e
        exact add_right_cancel e
    funext j
    have hs : ∑ t ∈ Iio i, B i t*A t j = ∑ t ∈ Iio i, D i t*A t j :=
      sum_congr rfl fun t ht => by rw [eq t (mem_Iio.mp ht)]
    have := key j
    rw [hs] at this
    exact add_right_cancel this
  exact funext fun i => WellFoundedLT.induction i aux


def code (A B : Aₙ) (π : State n) (a : cells π) := (B*A) a.val.1 (π a.val.2)

theorem decode {A B C D : Aₙ} {π : State n} (hp : Function.Injective π)
    (ha : Upper A) (hc : Upper C)
    (hb : Normal A B π) (hd : Normal C D π)
    (he : code A B π = code C D π) : A = C := by
  apply unique ha hc hb hd
  ext i j
  obtain ⟨l,rfl⟩ := (Finite.injective_iff_bijective.mp hp).2 j
  by_cases h : (i,l) ∈ cells π
  · exact congrFun he ⟨(i,l),h⟩
  rw [hb.zero _ _ h,hd.zero _ _ h]


end Traces

end UnitriangularModularDiameter.FixedModulus
