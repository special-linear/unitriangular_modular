module

public import FixedModulusAsymptotics.Lower.Counting.Bridge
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

namespace Path

open Finset

noncomputable section

set_option maxHeartbeats 600000


abbrev Row := List ℕ
abbrev V := Row → ℝ
abbrev Op := V →ₗ[ℝ] V

def mass : Row → ℕ
  | [] => 0
  | _::l => l.sum + mass l

def Below (l k : Row) := k.sum = l.sum ∧ mass k < mass l

theorem Below.trans {l k u : Row} (h : Below l k) (g : Below k u) : Below l u :=
  ⟨g.1.trans h.1,g.2.trans h.2⟩

theorem Below.cons {l k : Row} (h : Below l k) (a : ℕ) : Below (a::l) (a::k) :=
  ⟨by simp [h.1],by simpa [mass,h.1] using h.2⟩

/-- A nonnegative triangular operator with diagonal in [0,b]. -/
def Tri (M : Op) (b : ℝ) :=
  ∀ l, ∃ d : ℝ, 0 ≤ d ∧ d ≤ b ∧
    ∀ f : V, (∀ k, Below l k → 0 ≤ f k) → d * f l ≤ M f l

variable {M N : Op} {a b : ℝ}

theorem Tri.mono (h : Tri M a) (l : Row) {f g : V}
    (hl : f l ≤ g l) (hk : ∀ k, Below l k → f k ≤ g k) : M f l ≤ M g l := by
  obtain ⟨d,hd,_,hu⟩ := h l
  have he := hu (g-f) (fun k he => sub_nonneg.mpr (hk k he))
  rw [map_sub,Pi.sub_apply,Pi.sub_apply] at he
  exact sub_nonneg.mp ((mul_nonneg hd (sub_nonneg.mpr hl)).trans he)

theorem Tri.pos (h : Tri M a) (f : V) (hf : ∀ k, 0 ≤ f k) (l : Row) : 0 ≤ M f l := by
  simpa using h.mono l (f := 0) (g := f) (hf l) (fun k _ => hf k)

theorem Tri.comp (h : Tri M a) (g : Tri N b) (ha : 0 ≤ a) : Tri (M.comp N) (a*b) := by
  intro l
  obtain ⟨d,hd,hd',hu⟩ := h l
  obtain ⟨e,he,he',hv⟩ := g l
  refine ⟨d*e,mul_nonneg hd he,mul_le_mul hd' he' he ha,fun f hf => ?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hv f hf) hd).trans (hu (N f) ?_)
  intro k hk
  obtain ⟨u,hu,_,he⟩ := g k
  exact (mul_nonneg hu (hf k hk)).trans (he f (fun w hw => hf w (hk.trans hw)))

theorem Tri.smul (h : Tri M a) (hb : 0 ≤ b) : Tri (b • M) (b*a) := by
  intro l
  obtain ⟨d,hd,hd',hu⟩ := h l
  refine ⟨b*d,mul_nonneg hb hd,mul_le_mul_of_nonneg_left hd' hb,fun f hf => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu f hf) hb

theorem Tri.unique (h : Tri M a) (ha : a < 1) (f g : V)
    (he : ∀ l, f l - M f l = g l - M g l) : f = g := by
  suffices hh : ∀ x : V, (∀ l, x l = M x l) → x = 0 by
    apply sub_eq_zero.mp
    apply hh
    intro l
    rw [map_sub,Pi.sub_apply,Pi.sub_apply]
    linarith [he l]
  intro x hx
  ext l
  induction l using (measure mass).wf.induction with
  | h l ih =>
    obtain ⟨d,_,hd,hu⟩ := h l
    have hh := hu x (fun k hk => (ih k hk.2).symm.le)
    have hg := hu (-x) (by intro k hk; simp [ih k hk.2])
    rw [map_neg,Pi.neg_apply,Pi.neg_apply,← hx l] at hg
    rw [← hx l] at hh
    have he : (1-d)*x l = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left (by linarith)


theorem Tri.exists_solution (h : Tri M a) (ha : a < 1) (f : V) :
    ∃ g : V, ∀ l, g l - M g l = f l := by
  classical
  choose d hd hd' hu using h
  let L (l : Row) (F : ∀ k, mass k < mass l → ℝ) : ℝ :=
    (f l + M (fun k => if h : mass k < mass l then F k h else 0) l)/(1-d l)
  let g : V := (measure mass).wf.fix L
  refine ⟨g,fun l => ?_⟩
  let u : V := fun k => if mass k < mass l then g k else 0
  have he : g l = (f l + M u l)/(1-d l) := by
    exact WellFounded.fix_eq (measure mass).wf L l
  have h0 := hu l (g-u) (by intro k hk; simp [u,hk.2])
  have h1 := hu l (u-g) (by intro k hk; simp [u,hk.2])
  have he' : u l = 0 := by simp [u]
  simp only [map_sub,Pi.sub_apply,he'] at h0 h1
  have hh := (eq_div_iff (show 1-d l ≠ 0 by linarith [hd' l])).mp he
  linarith

theorem Tri.inverse (h : Tri M a) (ha : a < 1) :
    ∃ N : Op, Tri N (1/(1-a)) ∧ ∀ (f : V) l, N f l = f l + M (N f) l := by
  choose g hg using h.exists_solution ha
  let N : Op := {
    toFun := g
    map_add' := by
      intro f u
      apply h.unique ha
      intro l
      rw [hg,map_add,Pi.add_apply,Pi.add_apply,Pi.add_apply]
      linarith [hg f l,hg u l]
    map_smul' := by
      intro c f
      apply h.unique ha
      intro l
      simp only [hg,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [← mul_sub,hg] }
  have he (f : V) (l : Row) : N f l = f l + M (N f) l := by
    change g f l = f l + M (g f) l
    linarith [hg f l]
  refine ⟨N,?_,he⟩
  intro l
  induction l using (measure mass).wf.induction with
  | h l ih =>
    obtain ⟨d,hd,hd',hu⟩ := h l
    have hp : 0 < 1-d := by linarith
    refine ⟨1/(1-d),by positivity,one_div_le_one_div_of_le (by linarith) (by linarith),?_⟩
    intro f hf
    have hh := hu (N f) (by
      intro k hk
      obtain ⟨b,hb,_,hbk⟩ := ih k hk.2
      exact (mul_nonneg hb (hf k hk)).trans (hbk f (fun w hw => hf w (hk.trans hw))))
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith [he f l]

def inv (M : Op) : Op :=
  open Classical in
  if h : ∃ N : Op, Tri N 2 ∧ ∀ (f : V) l, N f l = f l + M (N f) l then h.choose else 0

theorem Tri.inv_spec (h : Tri M a) (ha : a ≤ 1/2) :
    Tri (inv M) 2 ∧ ∀ (f : V) l, inv M f l = f l + M (inv M f) l := by
  have hh : ∃ N : Op, Tri N 2 ∧ ∀ (f : V) l, N f l = f l + M (N f) l := by
    obtain ⟨N,hN,he⟩ := h.inverse (by linarith)
    refine ⟨N,?_,he⟩
    intro l
    obtain ⟨d,hd,hd',hu⟩ := hN l
    exact ⟨d,hd,hd'.trans ((div_le_iff₀ (by linarith : 0 < 1-a)).mpr (by linarith)),hu⟩
  rw [inv,dite_eq_left hh]
  exact hh.choose_spec


end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
