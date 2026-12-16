module

public import FixedModulusDiameter.Records
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Weight estimates for languages of signed words -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {d m : ℕ}

namespace Syllables

abbrev Letter (d : ℕ) := Fin d × ℤˣ
abbrev Lang (d : ℕ) := Set (Word d)

def cat (U V : Lang d) : Lang d :=
  {w | ∃ u ∈ U, ∃ v ∈ V, u ++ v = w}

def atom (w : Word d) : Lang d := {w}

def runs (x : Letter d) (k : ℕ) : Lang d := {w | ∃ n : ℕ, List.replicate (k+n) x = w}

def Bound (t : ℝ) (U : Lang d) (a : ℝ) : Prop :=
  ∀ s : Finset (Word d), (∀ w ∈ s, w ∈ U) → ∑ w ∈ s, t ^ w.length ≤ a

variable {U V : Lang d} {a b t : ℝ}

theorem Bound.nonneg (h : Bound t U a) : 0 ≤ a := by
  simpa using h ∅ (by simp)

theorem Bound.weaken (h : Bound t U a) (hle : a ≤ b) : Bound t U b :=
  fun s hs => (h s hs).trans hle

theorem Bound.subset (h : Bound t U a) (hsub : V ⊆ U) : Bound t V a :=
  fun s hs => h s fun w hw => hsub (hs w hw)

theorem Bound.union (hu : Bound t U a) (hv : Bound t V b) :
    Bound t (U ∪ V) (a+b) := by
  classical
  intro s hs
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun w => w ∈ U)]
  refine add_le_add (hu _ fun w hw => (Finset.mem_filter.mp hw).2) (hv _ ?_)
  intro w hw
  obtain ⟨hw,hn⟩ := Finset.mem_filter.mp hw
  exact (hs w hw).resolve_left hn

theorem Bound.cat (hu : Bound t U a) (hv : Bound t V b) (ht : 0 ≤ t) :
    Bound t (cat U V) (a*b) := by
  classical
  intro s hs
  have split (w) (hw : w ∈ s) : ∃ u v, u ∈ U ∧ v ∈ V ∧ u ++ v = w := by
    obtain ⟨u,hu,v,hv,h⟩ := hs w hw
    exact ⟨u,v,hu,hv,h⟩
  choose! u v spec using split
  have h₁ := hu (s.image u) (by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    exact (spec w hw).1)
  have h₂ := hv (s.image v) (by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    exact (spec w hw).2.1)
  refine le_trans ?_ (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun _ _ => pow_nonneg ht _) hu.nonneg)
  rw [Finset.sum_mul_sum]
  have hprod := Finset.sum_product (s.image u) (s.image v)
    (fun z => t ^ z.1.length * t ^ z.2.length)
  rw [← hprod]
  apply Finset.sum_le_sum_of_injOn (fun w => (u w, v w))
  · intro i hi j hj he
    exact (spec i hi).2.2.symm.trans ((congrArg
      (fun z : Word d × Word d => z.1 ++ z.2) he).trans (spec j hj).2.2)
  · exact Finset.image_subset_iff.mpr fun w hw =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem u hw, Finset.mem_image_of_mem v hw⟩
  · intro w hw
    rw [← congrArg List.length (spec w hw).2.2, List.length_append, pow_add]
  · exact fun _ _ _ => mul_nonneg (pow_nonneg ht _) (pow_nonneg ht _)

theorem bound_atom (ht : 0 ≤ t) (w : Word d) : Bound t (atom w) (t ^ w.length) := by
  intro s hs
  simpa using Finset.sum_le_sum_of_subset_of_nonneg (s := s) (t := {w})
    (f := fun z => t ^ z.length) (fun _ hz => Finset.mem_singleton.mpr (hs _ hz))
    (fun _ _ _ => pow_nonneg ht _)

theorem bound_nil (ht : 0 ≤ t) : Bound t (atom ([] : Word d)) 1 := by
  simpa using bound_atom ht ([] : Word d)

theorem bound_letter (ht : 0 ≤ t) (x : Letter d) : Bound t (atom [x]) t := by
  simpa using bound_atom ht [x]

theorem bound_runs (ht : 0 ≤ t) (ht' : t < 1) (x : Letter d) (k : ℕ) :
    Bound t (runs x k) (t ^ k / (1-t)) := by
  intro s hs
  choose! f hf using (show ∀ w ∈ s, ∃ n : ℕ, List.replicate (k+n) x = w from hs)
  have he : Set.InjOn f ↑s := by
    intro i hi j hj h
    exact (hf i hi).symm.trans (by rw [h, hf j hj])
  have hg := hasSum_geometric_of_lt_one ht ht'
  have hb := hg.summable.sum_le_tsum (s.image f) (fun _ _ => pow_nonneg ht _)
  rw [hg.tsum_eq, Finset.sum_image he] at hb
  rw [div_eq_mul_inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (pow_nonneg ht _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  rw [← congrArg List.length (hf w hw),List.length_replicate,pow_add]

theorem Bound.hasSum (ht : 0 ≤ t) (h : Bound t U a) :
    ∃ r : ℝ, HasSum (fun w : U => t ^ w.val.length) r ∧ r ≤ a := by
  classical
  let f (w : U) := t ^ w.val.length
  have hb (s : Finset U) : ∑ w ∈ s, f w ≤ a := by
    have hh := h (s.image Subtype.val) (by
      intro x hx
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
      exact w.property)
    rwa [Finset.sum_image Subtype.val_injective.injOn] at hh
  have hs := summable_of_sum_le (f := f) (fun _ => pow_nonneg ht _) hb
  exact ⟨_, hs.hasSum, hs.tsum_le_of_sum_le hb⟩

end Syllables
end UnitriangularModularDiameter.FixedModulus
