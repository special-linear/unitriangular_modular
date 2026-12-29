module

public import FixedModulusAsymptotics.Upper.Binary.Colors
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

/-- u is evaluated in triangular order. On the subspace where the
previous coordinates vanish, the next pair of functionals agrees. -/
inductive Aligned : Space V → List (Form V) → List (Form V) → Prop
  | nil : Aligned ⊥ [] []
  | cons {K : Space V} {u v : List (Form V)} {f g : Form V} :
      (∀ z ∈ K, f z = g z) → Aligned (cut K f) u v → Aligned K (f::u) (g::v)

omit [FiniteDimensional F V] in
theorem Aligned.mono {K J : Space V} {u v : List (Form V)}
    (h : Aligned K u v) (hle : J ≤ K) : Aligned J u v := by
  induction h generalizing J with
  | nil => rw [le_bot_iff.mp hle]; exact .nil
  | cons he _ ih => exact .cons (fun z hz => he z (hle hz)) (ih (inf_le_inf_right _ hle))

omit [FiniteDimensional F V] in
theorem keep {K : Space V} {l : List (Form V)} (hk : K ≤ nulls l)
    {x y : V} (h : hits l x y) {z : V} (hz : z ∈ K) (a b : F) :
    hits l (x+a • z) (y+b • z) := by
  intro f hf
  simpa only [map_add,map_smul,nulls_mem.mp (hk hz) f hf,smul_zero,add_zero] using h f hf

theorem two_choices : ∀ a b c d : F, ∃ i j k l : F,
    (i ≠ k ∨ j ≠ l) ∧ covered (a+i) (b+j) = 2 ∧ covered (c+i) (d+j) = 2 ∧
      covered (a+k) (b+l) = 2 ∧ covered (c+k) (d+l) = 2 := by decide

theorem either_hit : ∀ a b i j k l : F, i ≠ k ∨ j ≠ l →
    2 ≤ covered (a+i) (b+j) + covered (a+k) (b+l) := by decide

omit [FiniteDimensional F V] in
theorem average2 {K : Space V} {f : Form V} {z : V} (hz : z ∈ K) (hf : f z = 1)
    {i j k l : F} (h : i ≠ k ∨ j ≠ l) (x y : V) (w : List (Form V)) :
    2*score K w x y ≤ score (cut K f) w (x+i • z) (y+j • z) +
      score (cut K f) w (x+k • z) (y+l • z) := by
  have aux (g : Form V) :
      2*value K g x y ≤ value (cut K f) g (x+i • z) (y+j • z) +
        value (cut K f) g (x+k • z) (y+l • z) := by
    by_cases hk : K ≤ LinearMap.ker g
    · have h' : cut K f ≤ LinearMap.ker g := inf_le_left.trans hk
      have hh : g z = 0 := hk hz
      simp [value,hk,h',hh,two_mul]
    by_cases hh : cut K f ≤ LinearMap.ker g
    · have h1 : g z = 1 := by
        obtain ⟨a,ha,hg⟩ := active hk
        have hv : a - f a • z ∈ cut K f := by
          refine ⟨K.sub_mem ha (K.smul_mem _ hz),?_⟩
          simp [hf]
        have he : g (a - f a • z) = 0 := hh hv
        rw [map_sub,map_smul,hg,smul_eq_mul] at he
        exact (show ∀ x y : F, 1-x*y = 0 → y = 1 by decide) _ _ he
      simp only [value,ite_eq_right hk,ite_eq_left hh,map_add,map_smul,h1,
        smul_eq_mul,mul_one]
      exact either_hit _ _ _ _ _ _ h
    simp [value,hk,hh]
  induction w with
  | nil => simp [score]
  | cons g w ih =>
    simp only [score_cons]
    have := aux g
    omega


/-- With two admissible choices the average on all other forms
cannot decrease. Each free position earns two additional hits. -/
theorem fill {K : Space V} {u v : List (Form V)} (h : Aligned K u v)
    {p : List (Form V)} (hk : K ≤ nulls p) {x y : V} (hp : hits p x y)
    (l : List (Form V)) :
    ∃ a b, hits p a b ∧ score K (l++u++v) x y + 2*finrank F K ≤
      raw (l++u++v) a b := by
  induction h generalizing x y l with
  | nil => exact ⟨x,y,hp,by simp [score_raw]⟩
  | @cons K u v f g he ha ih =>
    by_cases h : K ≤ LinearMap.ker f
    · have h' : cut K f = K := inf_eq_left.mpr h
      rw [h'] at ih
      obtain ⟨a,b,hh,hb⟩ := ih hk hp (f::g::l)
      refine ⟨_,_,hh,?_⟩
      simp only [score_append,raw_append,score_cons,raw_cons] at hb ⊢
      omega
    obtain ⟨z,hz,hf⟩ := active h
    have hg : g z = 1 := (he z hz).symm.trans hf
    have hn : ¬K ≤ LinearMap.ker g := by
      intro h'
      have h0 : g z = 0 := h' hz
      exact one_ne_zero (hg.symm.trans h0)
    obtain ⟨i,j,k,l',hd,hi,hj,hk',hl⟩ := two_choices (f x) (f y) (g x) (g y)
    have h2 := average2 hz hf hd x y (l++u++v)
    have hex : ∃ a b : F, covered (f x+a) (f y+b) = 2 ∧ covered (g x+a) (g y+b) = 2 ∧
        score K (l++u++v) x y ≤ score (cut K f) (l++u++v) (x+a • z) (y+b • z) := by
      by_cases h3 : score K (l++u++v) x y ≤ score (cut K f) (l++u++v) (x+i • z) (y+j • z)
      · exact ⟨_,_,hi,hj,h3⟩
      exact ⟨_,_,hk',hl,by omega⟩
    obtain ⟨a,b,ha,hb,hc⟩ := hex
    have hle : cut K f ≤ nulls p := inf_le_left.trans hk
    obtain ⟨X,Y,hh,hh'⟩ := ih hle (keep hk hp hz a b) (f::g::l)
    have hfg : cut K f ≤ LinearMap.ker g := by
      intro w hw
      exact (he w hw.1).symm.trans hw.2
    have hff : cut K f ≤ LinearMap.ker f := inf_le_right
    refine ⟨_,_,hh,?_⟩
    simp only [score_append,raw_append,score_cons,raw_cons] at hc hh' ⊢
    rw [value,ite_eq_left hff,value,ite_eq_left hfg] at hh'
    simp only [map_add,map_smul,hf,hg,smul_eq_mul,mul_one,ha,hb] at hh'
    rw [value,ite_eq_right h,value,ite_eq_right hn]
    have := cut_loss K f
    omega

theorem masks [Finite V] {l u v p q : List (Form V)} (hu : nulls u = ⊥)
    (hv : nulls v = ⊥) (ha : Aligned ⊤ u v)
    {r : ℕ} (hr : r + finrank F (nulls l) ≤ finrank F V)
    {x y : V} (hp : ∀ f ∈ p, f x ≠ 0) (hq : ∀ f ∈ q, f y ≠ 0) :
    ∃ a b, hits (p++q) a b ∧
      3*(4*finrank F V+r) ≤ 3*raw (l++u++v) a b + 7*(p.length+q.length) := by
  obtain ⟨a,b,h,hb⟩ := prepare hu hv hr hp hq
  obtain ⟨x,y,hx,hy⟩ := fill (ha.mono le_top) (le_refl _) h l
  exact ⟨_,_,hx,by omega⟩


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
