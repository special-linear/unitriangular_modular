module

public import FixedModulusAsymptotics.Lower.Counting.TraceLimit
public import FixedModulusDiameter.Lower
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


variable {d n : ℕ}

abbrev State (n : ℕ) := Fin n → Fin n

def count (σ : State n) (k z : ℕ) :=
  ∑ i, if i.val < k ∧ z ≤ (σ i).val then 1 else 0

def Dominates (π σ : State n) := ∀ k z, count π k z ≤ count σ k z

theorem count_next (σ : State n) (i : Fin n) (z : ℕ) :
    count σ (i.val+1) z = count σ i.val z + if z ≤ (σ i).val then 1 else 0 := by
  have hh : (if z ≤ (σ i).val then 1 else 0) = ∑ j : Fin n, if j = i then
      (if z ≤ (σ i).val then 1 else 0) else 0 := by simp
  rw [count,count,hh,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> first | rfl | (try subst j); omega

theorem count_swap {a b : Fin n} (hab : a.val+1 = b.val) (σ : State n)
    (k z : ℕ) (hk : k ≠ b.val) :
    count (σ ∘ Equiv.swap a b) k z = count σ k z := by
  rw [count,count,← Equiv.sum_comp (Equiv.swap a b) (fun i =>
    if i.val < k ∧ z ≤ (σ i).val then 1 else 0)]
  apply sum_congr rfl
  intro i _
  have he : (Equiv.swap a b i).val < k ↔ i.val < k := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  simp only [Function.comp_apply,he]

def compareAt (a b : Fin n) (σ : State n) :=
  if σ a < σ b then σ ∘ Equiv.swap a b else σ

theorem fixed_cut {a b : Fin n} (hab : a.val+1 = b.val) (σ : State n)
    (k z : ℕ) (hk : k ≠ b.val) :
    count (compareAt a b σ) k z = count σ k z := by
  unfold compareAt; split
  · exact count_swap hab _ _ _ hk
  rfl

theorem best {a b : Fin n} (hab : a.val+1 = b.val) (σ : State n) (z : ℕ) :
    count (compareAt a b σ) b.val z =
      min (count σ a.val z + 1) (count σ (b.val+1) z) := by
  let τ := compareAt a b σ
  have he : τ b ≤ τ a := by
    unfold τ compareAt
    split
    · simp; omega
    omega
  have ha := count_next τ a z
  have hb := count_next τ b z
  rw [hab] at ha
  unfold τ at *
  rw [fixed_cut hab _ a.val _ (by omega)] at ha
  rw [fixed_cut hab _ (b.val+1) _ (by omega)] at hb
  split_ifs at ha hb <;> omega

theorem advance {a b : Fin n} {π σ : State n}
    (hab : a.val+1 = b.val) (h : Dominates π σ) {ρ : State n}
    (ho : ρ = π ∨ ρ = π ∘ Equiv.swap a b) : Dominates ρ (compareAt a b σ) := by
  intro k z
  have hc (j) (hj : j ≠ b.val) : count ρ j z ≤ count σ j z := by
    rcases ho with rfl|rfl
    · exact h j z
    rw [count_swap hab _ _ _ hj]; exact h j z
  by_cases hk : k = b.val
  · rw [hk,best hab]
    have ha := count_next ρ a z
    have hb := count_next ρ b z
    rw [hab] at ha
    have := hc a.val (by omega)
    have := hc (b.val+1) (by omega)
    split_ifs at ha hb <;> omega
  rw [fixed_cut hab _ _ _ hk]
  exact hc _ hk


def below (σ : State n) (k z : ℕ) :=
  ∑ i, if k ≤ i.val ∧ (σ i).val < z then 1 else 0

theorem balance (σ : State n) (k z : ℕ) :
    below σ k z + ∑ i : Fin n, (if i.val < k then 1 else 0) =
      count σ k z + ∑ i, (if (σ i).val < z then 1 else 0) := by
  unfold below count
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

/-- Compare inversion counts by changing the thresholds
on the two sides of the inversion sum one at a time. -/
theorem Dominates.inversions {π σ : State n} (h : Dominates π σ)
    (hp : Function.Injective π) (hs : Function.Injective σ) : invs π ≤ invs σ := by
  have hb (k z : ℕ) : below π k z ≤ below σ k z := by
    have hc (τ : State n) (ht : Function.Injective τ) :
        ∑ i, (if (τ i).val < z then 1 else 0) = ∑ i : Fin n, if i.val < z then 1 else 0 :=
      Equiv.sum_comp (Equiv.ofBijective τ (Finite.injective_iff_bijective.mp ht))
        (fun i => if i.val < z then 1 else 0)
    have h1 := balance π k z
    have h2 := balance σ k z
    rw [hc _ hp] at h1
    rw [hc _ hs] at h2
    have := h k z
    omega
  calc
    _ ≤ ∑ i, ∑ j, if i < j ∧ π j < σ i then 1 else 0 := by
      rw [invs,sum_comm,sum_comm (f := fun i j => if i < j ∧ π j < σ i then 1 else 0)]
      exact sum_le_sum fun j _ => h j.val ((π j).val+1)
    _ ≤ _ := sum_le_sum fun i _ => hb (i.val+1) (σ i).val

def greedy (i : Fin d) : State (d+1) → State (d+1) := compareAt i.castSucc i.succ

def play : List (Fin d) → State (d+1)
  | [] => id
  | i::l => greedy i (play l)

theorem greedy_injective (i : Fin d) {σ : State (d+1)} (hs : Function.Injective σ) :
    Function.Injective (greedy i σ) := by
  unfold greedy compareAt
  split
  · exact hs.comp (Equiv.swap _ _).injective
  exact hs

theorem play_injective (l : List (Fin d)) : Function.Injective (play l) := by
  induction l with
  | nil => exact Function.injective_id
  | cons i l ih => exact greedy_injective i ih

theorem greedy_invs (i : Fin d) (σ : State (d+1)) :
    invs (greedy i σ) = invs σ + if σ i.castSucc < σ i.succ then 1 else 0 := by
  unfold greedy compareAt
  split
  next h =>
    simpa [h,h.not_gt] using invs_swap (x := i.castSucc) (y := i.succ) rfl σ
  simp

theorem greedy_idem (i : Fin d) (σ : State (d+1)) :
    greedy i (greedy i σ) = greedy i σ := by
  unfold greedy compareAt
  split
  next h => simp [h.not_gt]
  next _ => simp

variable {m p : ℕ}

/-- A word applied by left letters is read from the right. -/
theorem flag_word [Fact p.Prime] (f : ZMod m →+* ZMod p) (w : Word d) :
    ∃ B π, Flag ((matrix (w.eval m)).map f) B π ∧
      Dominates π (play (w.map Prod.fst)) := by
  induction w with
  | nil =>
    have he : (matrix (Word.eval ([] : Word d) m)).map f = 1 := by
      change ((1 : SquareMatrix d m).map f) = _
      ext i j; simp [Matrix.one_apply,apply_ite]
    rw [he]
    refine ⟨1,id,⟨fun _ => Matrix.one_apply_eq _,fun _ _ h => Matrix.one_apply_ne h.ne,
      Function.injective_id,?_,?_⟩,fun _ _ => le_rfl⟩
    · simp
    intro i j h
    rw [one_mul]; exact Matrix.one_apply_ne (ne_of_lt h)
  | cons a w ih =>
    obtain ⟨i,u⟩ := a
    obtain ⟨B,π,h,hp⟩ := ih
    rw [word_step]
    let z : ZMod p := ((u:ℤ):ZMod p)
    have he : (-z)*(-z) = 1 := by
      unfold z; rcases Int.units_eq_one_or u with rfl|rfl <;> simp
    have hh := step (x := i.castSucc) (y := i.succ) (e := -z)
      (A := Matrix.transvection i.castSucc i.succ z * (matrix (Word.eval w m)).map f)
      (B := B) (π := π) (by rwa [← Matrix.mul_assoc,
        Matrix.transvection_mul_transvection_same i.castSucc i.succ (by simp [Fin.ext_iff]),neg_add_cancel,
        Matrix.transvection_zero,Matrix.one_mul]) rfl he
    refine ⟨_,_,hh,advance (a := i.castSucc) (b := i.succ) rfl hp ?_⟩
    unfold nextPerm; split <;> simp


end Traces

end UnitriangularModularDiameter.FixedModulus
