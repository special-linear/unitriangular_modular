module

public import FixedModulusAsymptotics.Upper.Binary.BinaryForms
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

namespace Two


open Module

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 2
local notation "M" => (1 : SquareMatrix d 2)


variable {p c j i : Fin (d+1)}

def amount (s : Finset I) (y : Row d) := ∑ a ∈ s, wt (y a)

def form (g : G) (J : Finset I) (i : I) (U : Finset I) : Form (Data J) :=
  ∑ l ∈ U, matrix g i l • imageAt g J l

theorem form_eval (g : G) (J : Finset I) (i : I) (U : Finset I) (x : Data J) :
    form g J i U x = ∑ l ∈ U, matrix g i l * imageAt g J l x := by
  simp [form,LinearMap.sum_apply]

def Can (g : G) (p c j i : I) := ∃ x : Data (Ioo c j),
  (∀ a ∈ Ioc p c, imageAt g (Ioo c j) a x = 0) ∧ form g (Ioo c j) i (Ioo c j) x ≠ 0

noncomputable def needs (g : G) (c j i : I) (S : Finset I) :=
  (S.filter fun a => matrix g i a ≠ 0).toList.map
    (fun a => form g (Ioo c j) i (Ico a j))

theorem needs_len (g : G) (c j i : I) (S : Finset I) :
    (needs g c j i S).length = amount S (matrix g i) := by
  simp [needs,amount,wt,Finset.card_filter,ite_not]

theorem cut_sets (hp : p ≤ c) (hj : c < j) : Ioc p c ∪ Ioo c j = Ioo p j := by
  ext; simp; omega

theorem split_sum {α : Type} [AddCommMonoid α] (f : I → α) (hp : p ≤ c) (hj : c < j) :
    ∑ a ∈ Ioo p j, f a = (∑ a ∈ Ioc p c, f a) + ∑ a ∈ Ioo c j, f a := by
  rw [← cut_sets hp hj,sum_union (by simp [Finset.disjoint_left]; intros; omega)]

theorem can_left (g : G) (h : Can g p c j i) :
    ∃ x, ∀ f ∈ needs g c j i (Ioc p c), f x ≠ 0 := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,?_⟩
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  have hh := mem_Ioc.mp (mem_filter.mp (mem_toList.mp ha)).1
  rw [form_eval]
  rw [form_eval] at he
  refine ne_of_eq_of_ne (sum_subset (s₁ := Ioo c j) (by intro l; simp; omega) ?_).symm he
  intro l hl hn
  rw [hx l (by simp at hl hn ⊢; omega),mul_zero]

theorem can_right (g : G) (h : Can g p c j i) :
    ∃ y, ∀ f ∈ needs g c j i (Ioo c j), f y ≠ 0 := by
  let J := Ioo c j
  let U := J.filter (fun a => matrix g i a ≠ 0)
  have hn : U.Nonempty := by
    obtain ⟨x,_,he⟩ := h
    rw [form_eval] at he
    obtain ⟨l,hl,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact ⟨l,mem_filter.mpr ⟨hl,left_ne_zero_of_mul hh⟩⟩
  let s := U.max' hn
  let y : Data J := fun a => matrix g a s
  have hs : s ∈ U := max'_mem _ _
  have hsj := mem_Ioo.mp (mem_filter.mp hs).1
  have hh (a : I) (ha : a ∈ J) : imageAt g J a y = M a s := by
    rw [image_eq]
    have hi : ∑ k, matrix g⁻¹ a k * matrix g k s = M a s := by
      change matrix (g⁻¹*g) a s = _
      rw [inv_mul_cancel]; rfl
    rw [← hi,← Finset.sum_subtype J (fun _ => Iff.rfl)
      (fun k => matrix g⁻¹ a k * matrix g k s)]
    apply sum_subset (subset_univ _)
    intro k _ hk
    have := mem_Ioo.mp ha
    by_cases h : k < a
    · rw [matrix_of_lt _ h,zero_mul]
    rw [matrix_of_lt g (show s < k by simp [J] at hk; omega),mul_zero]
  refine ⟨y,?_⟩
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  have ha' : a ∈ U := mem_toList.mp ha
  have has : a ≤ s := le_max' _ _ ha'
  have hac := (mem_Ioo.mp (mem_filter.mp ha').1).1
  rw [form_eval,sum_eq_single s]
  · rw [hh _ (mem_filter.mp hs).1,Matrix.one_apply_eq,mul_one]
    exact (mem_filter.mp hs).2
  · intro l hl hne
    rw [hh l (by simp [J] at hl ⊢; omega),Matrix.one_apply_ne hne,mul_zero]
  exact fun h => False.elim (h (mem_Ico.mpr ⟨has,hsj.2⟩))


def coverage (s : Finset I) {V : Type} [AddCommGroup V] [Module F V] (f : I → Form V) (x y : V) :=
  ∑ a ∈ s, covered (f a x) (f a y)

theorem coverage_eq {V : Type} [AddCommGroup V] [Module F V] (f : I → Form V) (x y : V) :
    raw (win c j f).reverse x y = coverage (Ioo c j) f x y := by
  simp only [raw,coverage,List.map_reverse,List.sum_reverse]
  rw [← sum_win]
  simp [win,List.map_ofFn,Function.comp_def]

/-- Three masks with full coverage on every nonempty row suffix. -/
theorem cover (g : G) (hp : p ≤ c) (hj : c < j) (h : Can g p c j i) :
    ∃ x y : Data (Ioo c j),
      (∀ a ∈ Ioo p j, (∃ l ∈ Ico a j, matrix g i l ≠ 0) →
        covered (form g (Ioo c j) i (Ico a j) x) (form g (Ioo c j) i (Ico a j) y) = 2) ∧
      3*(4*(Ioo c j).card + (cross g (Ioc p c) (Ioo c j)).rank) ≤
        3*(coverage (Ioo p j) (imageAt g (Ioo c j)) x y +
          coverage (Ioo c j) (coord (Ioo c j)) x y) + 7*amount (Ioo p j) (matrix g i) := by
  let J := Ioo c j
  let T := Ioc p c
  obtain ⟨x,hx⟩ := can_left g h
  obtain ⟨y,hy⟩ := can_right g h
  have ha := aligned g c j
  obtain ⟨hu,hv⟩ := vanish ha
  rw [top_inf_eq] at hu hv
  have hr := pref_rank g T J
  obtain ⟨a,b,hab,hc⟩ := masks hu hv ha (r := (cross g T J).rank)
    (l := T.toList.map (imageAt g J)) (by rw [finrank_pi,Fintype.card_coe]; exact hr.le) hx hy
  refine ⟨a,b,?_,?_⟩
  · intro l hl hh
    let U := (Ico l j).filter fun r => matrix g i r ≠ 0
    have hn : U.Nonempty := by simpa [U,Finset.filter_nonempty_iff] using hh
    let z := U.min' hn
    obtain ⟨h1,h2⟩ := mem_filter.mp (show z ∈ U from min'_mem _ _)
    have hz : z ∈ Ioo p j := by simp at h1 hl ⊢; omega
    have he : form g J i (Ico l j) = form g J i (Ico z j) := by
      unfold form
      symm
      refine sum_subset (by intro k; simp at h1 ⊢; omega) ?_
      intro k hk hk'
      have ht : matrix g i k = 0 := by
        by_contra ht
        exact hk' (mem_Ico.mpr ⟨min'_le _ _ (mem_filter.mpr ⟨hk,ht⟩ : k ∈ U),
          (mem_Ico.mp hk).2⟩)
      rw [ht,zero_smul]
    rw [he]
    apply covered_pos
    apply hab
    rw [← cut_sets hp hj] at hz
    rcases mem_union.mp hz with hz|hz
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨z,mem_toList.mpr (mem_filter.mpr ⟨hz,h2⟩),rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨z,mem_toList.mpr (mem_filter.mpr ⟨hz,h2⟩),rfl⟩)
  rw [raw_append,raw_append,coverage_eq,coverage_eq,needs_len,needs_len,finrank_pi,
    Fintype.card_coe] at hc
  have he : raw (T.toList.map (imageAt g J)) a b = coverage T (imageAt g J) a b := by
    rw [raw,coverage,List.map_map,← List.sum_toFinset _ (nodup_toList T),toList_toFinset]
    rfl
  rw [he] at hc
  unfold amount coverage at *
  rw [split_sum _ hp hj,split_sum (fun a => wt (matrix g i a)) hp hj]
  unfold T J at hc
  omega


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
