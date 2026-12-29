module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Potential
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

namespace Ternary

namespace Conflict

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three Pending

open Pending.Graph

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]


/-- Physical columns, addresses of representatives, number of doubles,
ordinary part of the current run, and whether the first token is D. -/
inductive Tiles (Z : Columns) :
    ℕ → List Col → List ℕ → ℕ → List ℕ → Bool → Prop where
  | nil (j) : Tiles Z j [] [] 0 [] false
  | zero {j l r d a k} : Tiles Z (j+1) l r d a k → Tiles Z j (0::l) r d a false
  | one {j l r d a} : Tiles Z (j+1) l r d a false →
      Tiles Z j (Z j::l) (j::r) d (j::a) false
  | pair {j l r d a k u} : Same (Z j) u → Tiles Z (j+2) l r d a k →
      Tiles Z j (Z j::u::l) (j::r) (d+1) [] true
  | triple {j l r d a k u} : Same (Z (j+1)) u → Tiles Z (j+3) l r d a k →
      Tiles Z j (Z j::Z (j+1)::u::l) (j::(j+1)::r) (d+1) [] false

variable {F : Ω → Read} {Z B : Columns} {i j n d : ℕ} {l s : List Col}
    {r a : List ℕ} {k : Bool} {q : Ω → Q}

theorem Tiles.range (h : Tiles Z j l r d a k) :
    (∀ y ∈ r, j ≤ y ∧ y < j+l.length) ∧ (∀ y ∈ a, y ∈ r) := by
  induction h with
  | nil => simp
  | zero _ ih =>
    refine ⟨?_,ih.2⟩
    intro y hy; have := ih.1 _ hy; simp only [List.length_cons]; omega
  | one _ ih =>
    constructor
    · intro y hy; simp only [List.length_cons]
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      have := ih.1 _ hy; omega
    intro y hy; simp only [List.mem_cons] at hy ⊢
    exact hy.imp_right (ih.2 y)
  | pair _ _ ih =>
    refine ⟨?_,by simp⟩
    intro y hy; simp only [List.length_cons]
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    have := ih.1 _ hy; omega
  | triple _ _ ih =>
    refine ⟨?_,by simp⟩
    intro y hy; simp only [List.length_cons]
    simp only [List.mem_cons] at hy
    rcases hy with rfl|rfl|hy
    · omega
    · omega
    have := ih.1 _ hy; omega

def draw (F : Ω → Read) (Z : Columns) (i : ℕ) (x : Ω) : R := F x (Z i)

omit [Fintype Ω] [Nonempty Ω] in
theorem FreshPart {t : List ℕ} (h : Fresh (draw F Z) r q) (ht : ∀ i ∈ t, i ∈ r) :
    Fresh (draw F Z) t q := by
  intro i hi
  obtain ⟨e,he,hr,hf⟩ := h _ (ht i hi)
  exact ⟨e,he,hr,fun j hj => hf j (ht j hj)⟩

theorem Tiles.begin_run (h : Tiles Z j l r d a k)
    (hs : ∀ x, Far j (q x) ∧ Valid (q x) j)
    (hp : avg (fun x => present (q x)) ≤ 1/3) :
    avg (fun x => fund B a (q x)) ≤ -(w*Pending.a*avg (fun x => present (q x))) := by
  apply initial B q _ hp
  intro x
  cases a with
  | nil => rfl
  | cons u v =>
    have hu := (h.range.1 u (h.range.2 u (by simp))).1
    obtain ⟨hf,hv⟩ := hs x
    cases he : q x with
    | none => rfl
    | some p =>
      have hp := (hv p he).1
      have hn := hf p he
      simp [debt,adjacent,ind,graph,show p.loc+1 ≠ u by omega]

omit [Fintype Ω] [Nonempty Ω] in
theorem fresh_pair (h : Fresh (draw F Z) (j::r) q) (hh : ∀ i ∈ r, j < i) :
    exposed q (draw F Z j) ∧
    Fresh (draw F Z) r (fun x => afterPair (q x) (draw F Z j x)) := by
  obtain ⟨e,he,hj,_⟩ := h _ (by simp : j ∈ j::r)
  refine ⟨⟨e,he,hj⟩,?_⟩
  intro i hi
  obtain ⟨e,he,hs,hh'⟩ := h i (by simp [hi])
  exact ⟨e,by simp [he,hh' j (by simp) (hh i hi).ne],hs,
    fun k hk => hh' k (by simp [hk])⟩

omit [Fintype Ω] [Nonempty Ω] in
theorem fresh_triple (h : Fresh (draw F Z) (j::(j+1)::r) q) (hh : ∀ i ∈ r, j+1 < i) :
    exposed q (draw F Z j) ∧
    (∃ e : Ω ≃ Ω, (∀ a, q (e a) = q a) ∧
      (∀ a, draw F Z (j+1) (e a) = draw F Z (j+1) a + 1) ∧
      (∀ a, draw F Z j (e a) = draw F Z j a)) ∧
    Fresh (draw F Z) r (fun x => send j (q x) (draw F Z j x) (draw F Z (j+1) x)) := by
  obtain ⟨e,he,hj,_⟩ := h _ (by simp : j ∈ j::(j+1)::r)
  obtain ⟨t,ht,hu,hv⟩ := h _ (by simp : j+1 ∈ j::(j+1)::r)
  refine ⟨⟨e,he,hj⟩,⟨t,ht,hu,hv j (by simp) (by omega)⟩,?_⟩
  intro i hi
  have hn := hh i hi
  obtain ⟨e,he,hs,hh'⟩ := h i (by simp [hi])
  exact ⟨e,by simp [he,hh' j (by simp) (by omega),hh' (j+1) (by simp) hn.ne],hs,
    fun k hk => hh' k (by simp [hk])⟩

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
