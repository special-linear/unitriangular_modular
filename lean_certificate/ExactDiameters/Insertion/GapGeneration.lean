module

public import GapSearch
import Mathlib.Data.List.Basic

/-! # Validity of records retained by the bounded search -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

deriving instance DecidableEq, ReflBEq, LawfulBEq for Piece

variable {m cap cost d : ℕ} {u v : Piece} {src : List Basis} {a : Store}

/-- All contributions are sums of single positive or negative insertions. -/
inductive Made (src : List Basis) : ℕ → Piece → Prop where
  | zero : Made src 0 empty
  | pos {x : Basis} : x ∈ src → Made src 1 x.1
  | neg {x : Basis} : x ∈ src → Made src 1 x.2
  | add {c d : ℕ} {v u : Piece} : Made src c v → Made src d u → Made src (c+d) (combine v u)

theorem made_times (h : Made src 1 v) (n : ℕ) : Made src n (times v n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [times]; exact .add ih h

theorem made_powers (h : Made src 1 v) (n : ℕ) :
    ∀ x ∈ powers v n, Made src x.1 x.2 := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact made_times h _

def Choices (src : List Basis) (z : List Options) : Prop :=
  ∀ r ∈ z, ∀ x ∈ r, Made src x.1 x.2

def Chain.All (P : ℕ → UInt64 → UInt64 → Prop) : Chain → Prop
  | .nil => True
  | .cons _ c x y r => P c x y ∧ r.All P

theorem all_rev {P : ℕ → UInt64 → UInt64 → Prop} {l s : Chain}
    (hl : l.All P) (hs : s.All P) : (l.rev s).All P := by
  induction l generalizing s with
  | nil => exact hs
  | cons n c x y l ih =>
    rw [Chain.All] at hl
    exact ih hl.2 ⟨hl.1,hs⟩

def Stored (m : ℕ) (src : List Basis) (i c : ℕ) (x y : UInt64) : Prop :=
  ∃ v, Made src c v ∧ c ≤ 10 ∧ sideKey m v = i ∧ reduce m v.lo = x ∧ reduce m v.hi = y

def Safe (m : ℕ) (src : List Basis) (a : Store) : Prop :=
  a.size = size m ∧ ∀ i (hi : i < a.size), Chain.All (Stored m src i) a[i]

theorem fold_good {α β : Type} {xs : List α} {P : β → Prop} {init : β} {f : β → α → β}
    (h : P init) (hf : ∀ b, P b → ∀ x ∈ xs, P (f b x)) : P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h
  | cons a xs ih =>
    exact ih (hf _ h _ List.mem_cons_self)
      (fun b hb x hx => hf b hb x (List.mem_cons_of_mem _ hx))

theorem put_safe (hv : Made src cost v) (hc : cost ≤ 10) (ha : Safe m src a) :
    Safe m src (put m cap cost v a) := by
  unfold put
  dsimp only
  split
  · rename_i hi
    split
    · exact ha
    split
    · exact ha
    refine ⟨by rw [Array.size_set]; exact ha.1,?_⟩
    intro j hj
    rw [Array.getElem_set]
    split
    · rename_i he
      subst j
      exact ⟨⟨v,hv,hc,rfl,rfl,rfl⟩,ha.2 _ hi⟩
    · exact ha.2 _ _
  · exact ha

theorem gather_safe {opts : List Options} {k : ℕ}
    (h : Choices src opts) (hc : cost ≤ 10)
    (hv : Made src d v) (hd : d+k = cost) (ha : Safe m src a) :
    Safe m src (gather m cap cost opts k v a) := by
  induction opts generalizing a k d v with
  | nil =>
    rw [gather]
    split
    · rename_i he
      have hh : d = cost := by omega
      exact put_safe (hh ▸ hv) hc ha
    · exact ha
  | cons opts xs ih =>
    rw [gather]
    split
    · rename_i he
      have hh : d = cost := by omega
      exact put_safe (hh ▸ hv) hc ha
    have tail : Choices src xs := fun r hr => h _ (List.mem_cons_of_mem _ hr)
    refine ih tail hv hd (fold_good ha ?_)
    intro b hb x hx
    split
    · exact ih tail (.add hv (h opts List.mem_cons_self x hx)) (by omega) hb
    · exact hb

theorem layer_safe {bs : List Basis} {all pos : List Options}
    (hc : cost ≤ 10) (hb : ∀ x ∈ bs, x ∈ src)
    (h : Choices src all) (hp : Choices src pos) (ha : Safe m src a) :
    Safe m src (layer m cap cost bs all pos a) := by
  unfold layer
  split
  · rename_i hh
    have he : 8 ≤ cost := of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1
    have ha' : Safe m src (if cost ≤ m/2 then gather m cap cost pos cost empty a else a) := by
      split
      · exact gather_safe hp hc .zero (by omega) ha
      · exact ha
    dsimp only
    split
    · exact fold_good ha' (fun b hsafe x hx =>
        gather_safe hp hc (.neg (hb x hx)) (by omega) hsafe)
    · exact ha'
  · exact gather_safe h hc .zero (by omega) ha

theorem records_safe (m cap limit : ℕ) (src : List Basis) :
    Safe m src (records m cap limit src) := by
  have hb : ∀ x ∈ src.eraseDups, x ∈ src := by
    intro x hx
    exact List.mem_eraseDups.mp hx
  have h : Choices src (src.eraseDups.map (signed m)) := by
    intro r hr x hx
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hx with hx|hx
    · exact made_powers (.pos (hb b hb')) _ _ hx
    · exact made_powers (.neg (hb b hb')) _ _ hx
  have hp : Choices src (src.eraseDups.map (positive m)) := by
    intro r hr x hx
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hr
    exact made_powers (.pos (hb b hb')) _ _ (List.mem_reverse.mp hx)
  have he : Safe m src (Array.replicate (size m) .nil) := by
    simp [Safe, Chain.All]
  have rev (b : Store) (ha : Safe m src b) : Safe m src (b.map (fun x => x.rev .nil)) := by
    refine ⟨by rw [Array.size_map]; exact ha.1,?_⟩
    intro i hi
    rw [Array.getElem_map]
    exact all_rev (ha.2 _ _) trivial
  apply rev
  refine fold_good he ?_
  intro b ha k hk
  have := List.mem_range.mp hk
  exact layer_safe (by omega) hb h hp ha

end UnitriangularModularDiameter.Exact.GapSearch
