module

public import FixedModulusAsymptotics.Lower.Counting.Compressed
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

open Pivots Finset


variable {d m : ℕ}


variable {z y t : ℝ} {A : ℕ → State (d+1) → ℝ}

def edge (z y : ℝ) (i : Fin d) (σ : State (d+1)) :=
  if σ i.castSucc < σ i.succ then z else y

/-- Row-sum inequalities for traces whose first letter is at least k.
A normal word may drop by at most one at each step. -/
structure Continuation (d : ℕ) (z y : ℝ) (A : ℕ → State (d+1) → ℝ) : Prop where
  pos : ∀ k, k ≤ d → ∀ σ, Function.Injective σ → 0 ≤ A k σ
  next : ∀ k, k ≤ d → ∀ σ, Function.Injective σ →
    1 + ∑ i : Fin d, (if k ≤ i.val then
      edge z y i σ * A (i.val-1) (greedy i σ) else 0) ≤ A k σ

def start (b : Option (Fin d)) := b.elim 0 (fun i => i.val-1)
def factor (y : ℝ) (b : Option (Fin d)) := b.elim 1 (fun _ => 1-y)
def desc (b : Option (Fin d)) (σ : State (d+1)) :=
  ∀ i, b = some i → ¬σ i.castSucc < σ i.succ

theorem greedy_desc (i : Fin d) (σ : State (d+1)) :
    desc (some i) (greedy i σ) := by
  rintro j h
  obtain rfl := Option.some.inj h
  unfold greedy compareAt
  split
  · simp; omega
  assumption

theorem reduced (h : Continuation d z y A) (b : Option (Fin d)) (σ : State (d+1))
    (hs : Function.Injective σ) (hb : desc b σ) :
    1 + ∑ i : Fin d, (if allowed b i then
      edge z y i σ * A (i.val-1) (greedy i σ) else 0) ≤ factor y b * A (start b) σ := by
  cases b with
  | none => simpa [start,factor,allowed] using h.next 0 (Nat.zero_le d) σ hs
  | some a =>
    have hh := h.next (a.val-1) (by omega) σ hs
    let f (i : Fin d) := edge z y i σ * A (i.val-1) (greedy i σ)
    have he (i : Fin d) : (if a.val-1 ≤ i.val then f i else 0) =
        (if allowed (some a) i then f i else 0) + (if a = i then y * A (a.val-1) σ else 0) := by
      by_cases hi : a = i
      · subst i; simp [f,allowed,edge,greedy,compareAt,hb a rfl]
      simp only [allowed,Option.some.injEq,forall_eq',hi,ne_eq,not_false_eq_true,
        and_true,ite_false,add_zero]
      simp only [show a.val-1 ≤ i.val ↔ a.val ≤ i.val+1 by omega]
    change 1 + ∑ i, (if a.val-1 ≤ i.val then f i else 0) ≤ _ at hh
    simp_rw [he] at hh
    rw [sum_add_distrib] at hh
    simp only [sum_ite_eq,mem_univ,ite_true] at hh
    change 1 + ∑ i, (if allowed (some a) i then f i else 0) ≤ (1-y) * A (a.val-1) σ
    linarith

noncomputable def cap (r y : ℝ) (A : ℕ → State (d+1) → ℝ)
    (b : Option (Fin d)) (σ : State (d+1)) :=
  r ^ invs σ * (factor y b * A (start b) σ)

theorem one_step (h : Continuation d z y A) (hy : 0 < y) (hy' : y < 1)
    (hr : 1 ≤ z/y) (hlee : lee m t ≤ y/(1-y))
    (b : Option (Fin d)) (σ : State (d+1)) (hs : Function.Injective σ) (hb : desc b σ) :
    (z/y)^invs σ + ∑ a : Piece d m, (if allowed b a.1 then
      t^len (m := m) a.2 * cap (z/y) y A (some a.1) (greedy a.1 σ) else 0) ≤
      cap (z/y) y A b σ := by
  have hr' : 0 < z/y := by linarith
  have hh := mul_le_mul_of_nonneg_left (reduced h b σ hs hb) (pow_nonneg hr'.le (invs σ))
  rw [mul_add,mul_one,mul_sum] at hh
  refine le_trans ?_ hh
  rw [Fintype.sum_prod_type]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  by_cases hi : allowed b i
  · simp only [ite_eq_left hi,← sum_mul]
    have hl : ∑ a : Label m, t^len (m := m) a = lee m t :=
      Fin.sum_univ_eq_sum_range (fun j => t^min (j+1) (m-(j+1))) _
    rw [hl]
    have hp := h.pos (i.val-1) (by omega) _ (greedy_injective i hs)
    have hq : 0 < 1-y := by linarith
    have hc : 0 ≤ cap (z/y) y A (some i) (greedy i σ) := by
      change 0 ≤ (z/y)^_ * ((1-y) * A (i.val-1) (greedy i σ))
      exact mul_nonneg (pow_nonneg hr'.le _) (mul_nonneg hq.le hp)
    refine (mul_le_mul_of_nonneg_right hlee hc).trans (le_of_eq ?_)
    unfold cap
    rw [greedy_invs,pow_add]
    simp only [factor,start,Option.elim,edge]
    split <;> field_simp
  simp [hi]

noncomputable def wt (r t : ℝ) (σ : State (d+1)) (l : Script d m) :=
  r ^ invs (scan σ l) * t ^ cost l

theorem wt_cons (r t : ℝ) (σ : State (d+1)) (a : Piece d m) (l : Script d m) :
    wt r t σ (a::l) = t^len (m := m) a.2 * wt r t (greedy a.1 σ) l := by
  simp only [wt,cost,List.map_cons,List.sum_cons,pow_add,scan,List.foldl_cons]
  ring


/-- Finite truncation by syllable count, with a prescribed previous index. -/
def scripts (m : ℕ) (b : Option (Fin d)) : ℕ → Finset (Script d m)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun a : Piece d m =>
      if allowed b a.1 then (scripts m (some a.1) n).image (a :: ·) else ∅)

theorem mem_scripts {n : ℕ} {l : Script d m} {b : Option (Fin d)}
    (hv : valid b l) (hl : l.length ≤ n) : l ∈ scripts m b n := by
  induction n generalizing l b with
  | zero => simp [scripts,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)]
  | succ n ih =>
    rw [scripts]
    cases l with
    | nil => exact mem_insert_self ..
    | cons a l =>
      have he := (show allowed b a.1 ∧ valid (some a.1) l from hv)
      refine mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,?_⟩)
      simp only [ite_eq_left he.1]
      exact mem_image_of_mem _ (ih he.2 (Nat.le_of_succ_le_succ hl))

theorem total (h : Continuation d z y A) (hy : 0 < y) (hy' : y < 1)
    (hr : 1 ≤ z/y) (ht : 0 < t) (hlee : lee m t ≤ y/(1-y))
    (n : ℕ) (b : Option (Fin d)) (σ : State (d+1)) (hs : Function.Injective σ) (hb : desc b σ) :
    ∑ l ∈ scripts m b n, wt (z/y) t σ l ≤ cap (z/y) y A b σ := by
  have hr' : 0 < z/y := by linarith
  induction n generalizing b σ with
  | zero =>
    rw [scripts,sum_singleton]
    have he := reduced h b σ hs hb
    have hz : 0 < z := (div_pos_iff_of_pos_right hy).mp hr'
    have h1 : 1 ≤ factor y b * A (start b) σ := by
      refine le_trans (le_add_of_nonneg_right ?_) he
      apply sum_nonneg; intro i _
      have hp := h.pos (i.val-1) (by omega) _ (greedy_injective i hs)
      unfold edge
      split_ifs <;> positivity
    simpa [wt,cost,scan,cap] using mul_le_mul_of_nonneg_left h1 (pow_nonneg hr'.le (invs σ))
  | succ n ih =>
    let F (a : Piece d m) := if allowed b a.1 then
      (scripts m (some a.1) n).image (a :: ·) else ∅
    have hx {a : Piece d m} {l : Script d m} (hl : l ∈ F a) : l.head? = some a := by
      unfold F at hl
      split at hl
      · obtain ⟨u,_,rfl⟩ := mem_image.mp hl; rfl
      simp at hl
    have hn : [] ∉ univ.biUnion F := by
      intro hl
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hl
      cases hx ha
    have hd : (↑(univ : Finset (Piece d m)) : Set (Piece d m)).PairwiseDisjoint F := by
      intro a _ c _ hne
      exact disjoint_left.mpr fun l ha hc => hne (Option.some.inj ((hx ha).symm.trans (hx hc)))
    rw [scripts,sum_insert hn,sum_biUnion hd]
    refine le_trans ?_ (one_step h hy hy' hr hlee b σ hs hb)
    refine add_le_add (by simp [wt,cost,scan]) (sum_le_sum fun a _ => ?_)
    by_cases ha : allowed b a.1
    · simp only [F,ite_eq_left ha]
      rw [sum_image (by intro x _ y _ he; exact (List.cons.inj he).2)]
      simp_rw [wt_cons]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih _ _ (greedy_injective _ hs) (greedy_desc _ _))
        (by positivity)
    simp [F,ha]

end Traces

end UnitriangularModularDiameter.FixedModulus
