module

public import FixedModulusAsymptotics.Upper.Sweeps.Rates
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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

abbrev F := ZMod 2

open Module

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

abbrev Form (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F
abbrev Space (V : Type) [AddCommGroup V] [Module F V] := Submodule F V

def cut (K : Space V) (f : Form V) := K ⊓ LinearMap.ker f

def nulls (l : List (Form V)) : Space V where
  carrier := {x | ∀ f ∈ l, f x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy f hf
    rw [map_add,hx f hf,hy f hf,zero_add]
  smul_mem' := by
    intro a x hx f hf
    rw [map_smul,hx f hf,smul_zero]

omit [FiniteDimensional F V] in
theorem nulls_mem {x : V} {l : List (Form V)} : x ∈ nulls l ↔ ∀ f ∈ l, f x = 0 := Iff.rfl

omit [FiniteDimensional F V] in
theorem nulls_cons (f : Form V) (l : List (Form V)) :
    nulls (f::l) = LinearMap.ker f ⊓ nulls l := by
  ext x
  simp [nulls_mem]

omit [FiniteDimensional F V] in
theorem nulls_append (l t : List (Form V)) :
    nulls (l++t) = nulls l ⊓ nulls t := by
  ext x
  simp [nulls_mem,or_imp,forall_and]

theorem cut_loss (K : Space V) (f : Form V) :
    finrank F K ≤ finrank F (cut K f) + 1 := by
  have := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker f)
  have := f.finrank_range_add_finrank_ker
  have := (K ⊔ LinearMap.ker f).finrank_le
  have he := (LinearMap.range f).finrank_le
  rw [finrank_self] at he
  unfold cut
  omega

theorem nulls_size (l : List (Form V)) :
    finrank F V ≤ finrank F (nulls l) + l.length := by
  induction l with
  | nil =>
    rw [show nulls ([] : List (Form V)) = ⊤ by ext; simp [nulls_mem]]
    simp
  | cons f l ih =>
    rw [nulls_cons,inf_comm,List.length_cons]
    have := cut_loss (nulls l) f
    unfold cut at *
    omega

def wt (a : F) : ℕ := if a = 0 then 0 else 1

def covered (a b : F) := wt a + wt b + wt (a+b)

theorem covered_pos : ∀ a b : F, a ≠ 0 ∨ b ≠ 0 → covered a b = 2 := by decide

open scoped Classical in
noncomputable def value (K : Space V) (f : Form V) (x y : V) :=
  if K ≤ LinearMap.ker f then covered (f x) (f y) else 1

noncomputable def score (K : Space V) (l : List (Form V)) (x y : V) :=
  (l.map (fun f => value K f x y)).sum

omit [FiniteDimensional F V] in
theorem score_cons (K : Space V) (f : Form V) (l : List (Form V)) (x y : V) :
    score K (f::l) x y = value K f x y + score K l x y := by simp [score]

omit [FiniteDimensional F V] in
theorem score_append (K : Space V) (l t : List (Form V)) (x y : V) :
    score K (l++t) x y = score K l x y + score K t x y := by simp [score]

/-- At least the rank of the restricted family is still attainable. -/
theorem rank_score (K : Space V) (l : List (Form V)) (x y : V) :
    finrank F K ≤ score K l x y + finrank F (K ⊓ nulls l : Space V) := by
  induction l with
  | nil =>
    rw [show nulls ([] : List (Form V)) = ⊤ by ext; simp [nulls_mem],inf_top_eq]
    omega
  | cons f l ih =>
    rw [score_cons,nulls_cons,inf_comm (LinearMap.ker f),← inf_assoc]
    have := cut_loss (K ⊓ nulls l) f
    by_cases h : K ≤ LinearMap.ker f
    · rw [inf_eq_left.mpr (inf_le_left.trans h)]
      omega
    rw [value,ite_eq_right h]
    unfold cut at *
    omega


def hits (l : List (Form V)) (x y : V) := ∀ f ∈ l, f x ≠ 0 ∨ f y ≠ 0

def raw (l : List (Form V)) (x y : V) :=
  (l.map (fun f => covered (f x) (f y))).sum

omit [FiniteDimensional F V] in
theorem score_raw (l : List (Form V)) (x y : V) :
    score ⊥ l x y = raw l x y := by simp [score,value,raw]

omit [FiniteDimensional F V] in
theorem raw_cons (f : Form V) (l : List (Form V)) (x y : V) :
    raw (f::l) x y = covered (f x) (f y) + raw l x y := by simp [raw]

omit [FiniteDimensional F V] in
theorem raw_append (l t : List (Form V)) (x y : V) :
    raw (l++t) x y = raw l x y + raw t x y := by simp [raw]

omit [FiniteDimensional F V] in
theorem hits_raw {l : List (Form V)} {x y : V} (h : hits l x y) :
    raw l x y = 2*l.length := by
  induction l with
  | nil => simp [raw]
  | cons f l ih =>
    rw [raw_cons,covered_pos _ _ (h f (by simp)),ih (fun g hg => h _ (by simp [hg])),
      List.length_cons]
    omega

omit [FiniteDimensional F V] in
theorem active {K : Space V} {f : Form V} (h : ¬K ≤ LinearMap.ker f) :
    ∃ z ∈ K, f z = 1 := by
  obtain ⟨z,hz,hf⟩ := Set.not_subset.mp h
  exact ⟨_,hz,(show ∀ x : F, x ≠ 0 → x = 1 by decide) _ hf⟩


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
