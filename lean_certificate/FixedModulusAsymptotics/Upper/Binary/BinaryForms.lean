module

public import FixedModulusAsymptotics.Upper.Binary.Cross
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


variable {p c j : Fin (d+1)}

theorem above (g : G) {x : Row d} {a : I} (h : ∀ i, a < i → x i = 0) :
    (matrix g).mulVec x a = x a := by
  change ∑ i, matrix g a i * x i = x a
  rw [sum_eq_single a]
  · rw [matrix_diagonal,one_mul]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h'|h'
    · rw [matrix_of_lt _ h',zero_mul]
    rw [h l h',mul_zero]
  · simp

theorem image_top (g : G) (x : Data (Ioo c j)) (a : I) (ha : j ≤ a) :
    imageAt g (Ioo c j) a x = 0 := by
  rw [image_eq]
  exact sum_eq_zero fun i _ => by
    rw [matrix_of_lt _ ((mem_Ioo.mp i.property).2.trans_le ha),zero_mul]

theorem aligned (g : G) (c j : I) :
    Aligned ⊤ (win c j (coord (Ioo c j))).reverse (win c j (imageAt g (Ioo c j))).reverse := by
  let J := Ioo c j
  let rec aux (a : I) (K : Space (Data J)) (h : ∀ x ∈ K, ∀ i, a ≤ i → embed J x i = 0) :
      Aligned K (win c a (coord J)).reverse (win c a (imageAt g J)).reverse := by
    by_cases ha : c.val+1 < a.val
    · obtain ⟨e,rfl⟩ : ∃ e : Fin d, e.succ = a :=
        ⟨⟨a.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
      have he : c < e.castSucc := by simp [Fin.lt_def] at *; omega
      rw [win_end _ _ he,win_end _ _ he,List.reverse_append,List.reverse_append,
        List.reverse_singleton,List.reverse_singleton,List.singleton_append,List.singleton_append]
      apply Aligned.cons
      · intro x hx
        exact (above g⁻¹ (x := embed J x) (a := e.castSucc)
          (fun i hi => h x hx i (by change e.val+1 ≤ i.val; change e.val < i.val at hi; omega))).symm
      apply aux
      intro x hx i hi
      rcases eq_or_lt_of_le hi with rfl|hl
      · exact hx.2
      exact h x hx.1 i (by change e.val+1 ≤ i.val; change e.val < i.val at hl; omega)
    have hk : K = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      funext i
      have hi := (mem_Ioo.mp i.property).1
      simpa only [embed_in x i.property,Pi.zero_apply] using h x hx i (by omega)
    have hnil (f : I → Form (Data J)) : win c a f = [] :=
      List.length_eq_zero_iff.mp (by rw [win_length]; omega)
    rw [hk,hnil,hnil]
    exact .nil
  termination_by a.val
  decreasing_by subst a; simp
  exact aux j ⊤ (fun x _ i hi => embed_out _ (by simp [J]; omega))

theorem vanish {V : Type} [AddCommGroup V] [Module F V] {K : Space V}
    {u v : List (Form V)} (ha : Aligned K u v) :
    K ⊓ nulls u = ⊥ ∧ K ⊓ nulls v = ⊥ := by
  induction ha with
  | nil => simp
  | @cons K u v f g he _ ih =>
    rw [nulls_cons,nulls_cons,← inf_assoc,← inf_assoc,
      show K ⊓ LinearMap.ker g = K ⊓ LinearMap.ker f by
        ext x
        simp only [Submodule.mem_inf,LinearMap.mem_ker]
        exact and_congr_right (fun hx => by rw [he x hx])]
    exact ih

theorem win_mem {α : Type} {a : α} {f : I → α} :
    a ∈ win c j f ↔ ∃ i ∈ Ioo c j, f i = a := by
  simp only [win,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,mem_Ioo.mpr ⟨by simp [Fin.lt_def]; omega,by simp [Fin.lt_def]; omega⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  have := mem_Ioo.mp hi
  refine ⟨⟨i.val-c.val-1,by omega⟩,?_⟩
  exact congrArg f (Fin.ext (by simp; omega))

theorem sum_win {α : Type} [AddCommMonoid α] (c j : I) (f : I → α) :
    (win c j f).sum = ∑ i ∈ Ioo c j, f i := by
  have he : (win c j id).toFinset = Ioo c j := by ext; simp [win_mem]
  have hd : (win c j id).Nodup := List.nodup_ofFn_ofInjective (by
    intro x y he; simp [Fin.ext_iff] at he; exact Fin.ext he)
  rw [← he,List.sum_toFinset f hd]
  simp [win,List.map_ofFn,Function.comp_def]

theorem pref_rank (g : G) (T J : Finset I) :
    (cross g T J).rank + finrank F (nulls (T.toList.map (imageAt g J))) = J.card := by
  have he : nulls (T.toList.map (imageAt g J)) = LinearMap.ker (cross g T J).mulVecLin := by
    ext x
    simp only [nulls_mem,List.mem_map,Finset.mem_toList,LinearMap.mem_ker]
    constructor
    · intro h; funext i
      rw [cross_eq]; exact h _ ⟨_,i.property,rfl⟩
    rintro h _ ⟨i,hi,rfl⟩
    exact (cross_eq _ T _ x ⟨i,hi⟩).symm.trans (congrFun h _)
  rw [he,col_nullity]

end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
