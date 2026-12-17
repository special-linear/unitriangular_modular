module

public import FixedModulusAsymptotics.Pivots
public import Mathlib.LinearAlgebra.Matrix.Rank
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


abbrev Row (d : ℕ) := Fin (d+1) → F
abbrev Data (s : Finset I) := ↥s → F

def embed (s : Finset I) : Data s →ₗ[F] Row d where
  toFun x i := if h : i ∈ s then x ⟨i,h⟩ else 0
  map_add' x y := by funext i; simp; split <;> simp
  map_smul' c x := by funext i; simp

@[simp] theorem embed_in {s : Finset I} (x : Data s) {i : I} (hi : i ∈ s) :
    embed s x i = x ⟨i,hi⟩ := by simp [embed,hi]

theorem embed_out {s : Finset I} (x : Data s) {i : I} (hi : i ∉ s) :
    embed s x i = 0 := by simp [embed,hi]

theorem expand {s : Finset I} (x : Data s) (f : I → F) :
    ∑ i, f i * embed s x i = ∑ i : s, f i * x i := by
  rw [← sum_subset (subset_univ s) (by intro i _ h; simp [embed_out x h]),
    sum_subtype s (p := fun i => i ∈ s) (by simp)]
  exact sum_congr rfl fun i _ => by rw [embed_in x i.property]

def coord (s : Finset I) (i : I) : Form (Data s) := (LinearMap.proj i).comp (embed s)

/-- Coordinate of Bq, with q extended by zero off the suffix. -/
def imageAt (g : G) (s : Finset I) (i : I) : Form (Data s) :=
  (LinearMap.proj i).comp ((matrix g⁻¹).mulVecLin.comp (embed s))

theorem image_eq (g : G) (s : Finset I) (i : I) (x : Data s) :
    imageAt g s i x = ∑ j : s, matrix g⁻¹ i j * x j :=
  expand x (matrix g⁻¹ i)

def cross (g : G) (T J : Finset I) := (matrix g⁻¹).submatrix
  (fun i : T => (i:I)) (fun j : J => (j:I))

theorem cross_eq (g : G) (T J : Finset I) (x : Data J) (i : T) :
    (cross g T J).mulVecLin x i = imageAt g J i x := (image_eq _ _ _ _).symm

theorem col_nullity (g : G) (T J : Finset I) :
    (cross g T J).rank + finrank F (LinearMap.ker (cross g T J).mulVecLin) = J.card := by
  simpa only [Matrix.rank,finrank_pi,Fintype.card_coe] using
    (cross g T J).mulVecLin.finrank_range_add_finrank_ker

theorem row_nullity (g : G) (T J : Finset I) :
    (cross g T J).rank + finrank F (LinearMap.ker (cross g T J).vecMulLinear) = T.card := by
  rw [← Matrix.rank_transpose,Matrix.rank,Matrix.mulVecLin_transpose,
    LinearMap.finrank_range_add_finrank_ker,finrank_pi,Fintype.card_coe]

theorem grow (g : G) (T J : Finset I) (i : I) {U W : Finset I}
    (hu : U ⊆ insert i T) (hw : W ⊆ J) :
    (cross g U W).rank ≤ (cross g T J).rank + 1 := by
  let V := insert i T
  have he : (cross g U W).rank ≤ (cross g V J).rank :=
    Matrix.rank_submatrix_le (cross g V J)
      (fun x : U => (⟨x,hu x.property⟩:V)) (fun x : W => (⟨x,hw x.property⟩:J))
  let K := LinearMap.ker (cross g T J).mulVecLin
  have h : cut K (imageAt g J i) ≤ LinearMap.ker (cross g V J).mulVecLin := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext a
    rw [cross_eq,Pi.zero_apply]
    have ha := a.property
    rcases mem_insert.mp ha with h|h
    · rw [h]; exact hx.2
    rw [← cross_eq g T J x ⟨a,h⟩]
    exact congrFun (LinearMap.mem_ker.mp hx.1) _
  have := Submodule.finrank_mono h
  have := cut_loss K (imageAt g J i)
  have := col_nullity g V J
  have := col_nullity g T J
  unfold K at *
  omega

noncomputable def test (g : G) (p c j : I) :=
  2*(c.val-p.val) + (cross g (Ioc p c) (Ioo c j)).rank

/-- B1 can equivalently choose the cut by the numerical threshold.
The rank can increase by at most one in a single step. -/
theorem critical (g : G) (p j : I) (hp : p < j) :
    ∃ c, p ≤ c ∧ c < j ∧ 800*test g p c j ≤ 1119*(j.val-p.val) ∧
      1119*(j.val-p.val) ≤ 800*test g p c j + 2400 := by
  classical
  let L := (Ico p j).filter fun c => 800*test g p c j ≤ 1119*(j.val-p.val)
  have h0 : L.Nonempty := by
    have hh := (cross g (Ioc p p) (Ioo p j)).rank_le_card_height
    rw [Fintype.card_coe,Fin.card_Ioc] at hh
    exact ⟨p,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,hp⟩,by unfold test; omega⟩⟩
  let c := L.max' h0
  obtain ⟨hc,he⟩ := mem_filter.mp (L.max'_mem h0)
  obtain ⟨hc,hj⟩ := mem_Ico.mp hc
  refine ⟨c,hc,hj,he,?_⟩
  let a : I := ⟨c.val+1,by omega⟩
  have ha : a.val = c.val+1 := rfl
  by_cases h : a < j
  · have hn : 1119*(j.val-p.val) < 800*test g p a j := by
      by_contra! h'
      have hl : a ∈ L := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,h⟩,h'⟩
      have hh : a ≤ c := le_max' L _ hl
      omega
    have hg := grow g (Ioc p c) (Ioo c j) a (U := Ioc p a) (W := Ioo a j)
      (by intro l hl; simp at hl ⊢; omega) (by intro l hl; simp at hl ⊢; omega)
    unfold test at *
    omega
  unfold test
  omega

end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
