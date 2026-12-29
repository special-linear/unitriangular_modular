module

public import FixedModulusAsymptotics.Upper.Binary.MaskRank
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

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem different : ∀ a b c d : F, a ≠ 0 ∨ b ≠ 0 →
    2 ≤ covered c d + covered (c+a) (d+b) := by decide

omit [FiniteDimensional F V] in
/-- Average a single color along all directions of J. Each newly
variable form has at least one chance in two of being covered. -/
theorem vary [Finite V] (K J : Space V) (x y : V) {a b : F} (h : a ≠ 0 ∨ b ≠ 0)
    (l : List (Form V)) :
    ∃ z ∈ J, score (K ⊔ J) l x y ≤ score K l (x+a • z) (y+b • z) := by
  classical
  let := Fintype.ofFinite J
  have one (f : Form V) :
      ∑ _ : J, value (K ⊔ J) f x y ≤
        ∑ z : J, value K f (x+a • (z:V)) (y+b • (z:V)) := by
    by_cases hk : K ≤ LinearMap.ker f
    · by_cases hj : J ≤ LinearMap.ker f
      · apply Finset.sum_le_sum
        intro z _
        have hz : f z = 0 := hj z.property
        simp [value,hk,hj,hz]
      obtain ⟨z,hz,hf⟩ := active hj
      let e : Equiv.Perm J := Equiv.addRight ⟨z,hz⟩
      let p (u : J) := value K f (x+a • (u:V)) (y+b • (u:V))
      have hp (u : J) : 1+1 ≤ p u + p (e u) := by
        have he : (e u:V) = (u:V) + z := rfl
        simp only [p,value,ite_eq_left hk,he,map_add,map_smul,hf,smul_eq_mul,
          mul_add,mul_one,← add_assoc]
        exact different a b _ _ h
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hp u)
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp e p] at hh
      simp only [value,ite_eq_right (show ¬K ⊔ J ≤ LinearMap.ker f from
        fun he => hj (le_sup_right.trans he))]
      change _ ≤ ∑ u, p u
      omega
    simp [value,hk]
  have aux (l : List (Form V)) :
      ∑ _ : J, score (K ⊔ J) l x y ≤
        ∑ z : J, score K l (x+a • (z:V)) (y+b • (z:V)) := by
    induction l with
    | nil => simp [score]
    | cons f l ih =>
      simp only [score_cons,Finset.sum_add_distrib]
      exact Nat.add_le_add (one f) ih
  by_contra! h'
  exact (aux l).not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun z _ => h' z z.property))

def color (l : List (Form V)) (x y : V) (a b : F) :=
  l.filter fun f => f x = a ∧ f y = b

omit [FiniteDimensional F V] in
theorem least (l : List (Form V)) (x y : V) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ 3*(color l x y a b).length ≤ l.length := by
  have hh : (color l x y 1 0).length + (color l x y 0 1).length +
      (color l x y 1 1).length ≤ l.length := by
    induction l with
    | nil => simp [color]
    | cons f l ih =>
      have bit : ∀ a : F, a = 0 ∨ a = 1 := by decide
      unfold color at *
      rcases bit (f x) with h|h <;> rcases bit (f y) with hy|hy <;>
        simp [h,hy] at * <;> omega
  by_cases h : 3*(color l x y 1 0).length ≤ l.length
  · exact ⟨1,0,by decide,h⟩
  by_cases h' : 3*(color l x y 0 1).length ≤ l.length
  · exact ⟨0,1,by decide,h'⟩
  exact ⟨1,1,by decide,by omega⟩

omit [FiniteDimensional F V] in
theorem recolor {l : List (Form V)} {x y z : V} {a b : F}
    (hh : hits l x y) (hz : z ∈ nulls (color l x y a b)) :
    hits l (x+a • z) (y+b • z) := by
  intro f hf
  rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul]
  have he : f x = a ∧ f y = b → f z = 0 := fun h =>
    nulls_mem.mp hz f (by simp [color,hf,h])
  exact (show ∀ x y a b t : F, x ≠ 0 ∨ y ≠ 0 → (x = a ∧ y = b → t = 0) →
    x+a*t ≠ 0 ∨ y+b*t ≠ 0 by decide) _ _ _ _ _ (hh _ hf) he


/-- The expected contribution from two bases and a prefix of rank r. -/
theorem baseline {l u v : List (Form V)} (hu : nulls u = ⊥) (hv : nulls v = ⊥)
    {r : ℕ} (hr : r + finrank F (nulls l) ≤ finrank F V)
    (J : Space V) (x y : V) :
    3*finrank F J + r ≤ score J (l++u++v) x y + finrank F V := by
  have ha := rank_score J u x y
  have hb := rank_score J v x y
  have hc := rank_score J l x y
  rw [hu,inf_bot_eq] at ha
  rw [hv,inf_bot_eq] at hb
  simp at ha hb
  have := Submodule.finrank_mono (show J ⊓ nulls l ≤ nulls l from inf_le_right)
  rw [score_append,score_append]
  omega

/-- Choose the colors for either exceptional subspace. -/
theorem prepare [Finite V] {l u v p q : List (Form V)} (hu : nulls u = ⊥) (hv : nulls v = ⊥)
    {r : ℕ} (hr : r + finrank F (nulls l) ≤ finrank F V)
    {x y : V} (hp : ∀ f ∈ p, f x ≠ 0) (hq : ∀ f ∈ q, f y ≠ 0) :
    ∃ a b, hits (p++q) a b ∧ 3*(4*finrank F V+r) ≤
      3*score (nulls (p++q)) (l++u++v) a b +
        6*finrank F (nulls (p++q)) + 7*(p.length+q.length) := by
  let K := nulls (p++q)
  have he : K = nulls p ⊓ nulls q := nulls_append _ _
  let t := l++u++v
  by_cases h : 3*finrank F K + 2*(p.length+q.length) ≤ 3*finrank F V
  · have hb := baseline hu hv hr (nulls p ⊔ nulls q) x y
    obtain ⟨z,hz,hz'⟩ := vary (nulls p) (nulls q) x y (a := 0) (b := 1) (by decide) t
    simp only [zero_smul,add_zero,one_smul] at hz'
    obtain ⟨w,hw,hw'⟩ := vary K (nulls p) x (y+z) (a := 1) (b := 0) (by decide) t
    have hk : K ≤ nulls p := he.le.trans inf_le_left
    rw [sup_eq_right.mpr hk,one_smul,zero_smul,add_zero] at hw'
    refine ⟨x+w,y+z,?_,?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact Or.inl (by rw [map_add,nulls_mem.mp hw _ h,add_zero]; exact hp f h)
      exact Or.inr (by rw [map_add,nulls_mem.mp hz _ h,add_zero]; exact hq f h)
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (nulls p) (nulls q)
    rw [← he] at hh
    have := nulls_size p
    have := nulls_size q
    unfold t K at *
    omega
  obtain ⟨a,b,hab,hc⟩ := least (p++q) x y
  let J := nulls (color (p++q) x y a b)
  have hk : K ≤ J := by
    intro w hw f hf
    exact nulls_mem.mp hw f (List.mem_filter.mp hf).1
  obtain ⟨z,hz,hz'⟩ := vary K J x y hab t
  rw [sup_eq_right.mpr hk] at hz'
  have hh : hits (p++q) x y := by
    intro f hf
    exact (List.mem_append.mp hf).imp (hp f) (hq f)
  refine ⟨_,_,recolor hh hz,?_⟩
  have hb := baseline hu hv hr J x y
  have := nulls_size (color (p++q) x y a b)
  rw [List.length_append] at hc
  unfold t J K at *
  omega


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
