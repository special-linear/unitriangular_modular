module

public import FixedModulusAsymptotics.TernaryMean
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.LinearCombination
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


/-! The pending tests in §§3–4. A column is indexed by the physical
tail position. The propagated coefficient is the negative of F in (5).
The extra tests for earlier vertices carry no scalar phase. -/

abbrev Col := ℕ → R
abbrev Columns := ℕ → Col
abbrev Q := Queue ℕ

variable (B : Columns)

def form (i : ℕ) : ℕ → Col → R
  | 0,Y => Y i
  | j+1,Y => form i j Y + if i < j then Y j * form i j (B j) else 0

def graph : Graph ℕ where
  coeff i j := form B i j (B j)
  adj i j := decide (i+1 = j)
  apart := by intro i j k hi hj; simp; omega

def add (Y : Col) (j : ℕ) (v : R) : Col := fun k => Y k + v * B j k

theorem form_add (i k j : ℕ) (Y : Col) (v : R) :
    form B i k (add B Y j v) = form B i k Y + v * form B i k (B j) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [form,ih,add]; split <;> ring

theorem form_start (i j : ℕ) (h : j ≤ i+1) (Y : Col) : form B i j Y = Y i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [form,ite_eq_right (by omega),add_zero,ih (by omega)]

def Valid (q : Q) (j : ℕ) :=
  ∀ p, q = some p → p.loc < j ∧ ∀ i ∈ p.old, i < p.loc

def test (j : ℕ) (q : Q) (H : R) (Y : Col) : Prop :=
  ∃ p, q = some p ∧ (H + p.r * form B p.loc j Y ≠ 0 ∨
    ∃ i ∈ p.old, form B i j Y ≠ 0)

def update (j : ℕ) (q : Q) (H : R) (Y : Col) (y v : R) :=
  test B j q (H+v*y) (add B Y j v)

theorem valid_next {j : ℕ} {q : Q} (h : Valid q j) (y : R) :
    Valid ((graph B).next j q y) (j+1) := by
  unfold Graph.next
  split
  · intro p hp; exact ⟨(h p hp).1.trans (by omega),(h p hp).2⟩
  cases q with
  | none => simp [Valid]
  | some p =>
    obtain ⟨hp,ho⟩ := h p rfl
    by_cases hh : (graph B).keep p j y
    · simp [Valid,hh,hp]
      exact fun i hi => (ho i hi).trans hp
    simp [Valid,hh]

theorem test_some (j : ℕ) (p : Last ℕ) (H : R) (Y : Col) :
    test B j (some p) H Y ↔
      (H + p.r * form B p.loc j Y ≠ 0 ∨ ∃ i ∈ p.old, form B i j Y ≠ 0) := by
  simp [test]

theorem blank {q : Q} {j : ℕ} (h : Valid q j) (H : R) (Y : Col)
    (ht : test B (j+1) q H Y) :
    ∃ v : R, v ≠ 0 ∧ Y j + v ≠ 0 ∧ update B j q H Y 0 v := by
  obtain ⟨p,rfl,hp⟩ := ht
  obtain ⟨hl,ho⟩ := h p rfl
  by_cases hy : Y j = 0
  · have aux : ∀ a b : R, a ≠ 0 → ∃ v : R, v ≠ 0 ∧ a+v*b ≠ 0 := by decide
    rcases hp with hh|⟨i,hi,hh⟩
    · rw [form,hy,ite_eq_left hl,zero_mul,add_zero] at hh
      obtain ⟨v,hv,he⟩ := aux _ (p.r*form B p.loc j (B j)) hh
      refine ⟨v,hv,by simpa [hy],p,rfl,Or.inl ?_⟩
      rw [form_add]
      convert he using 1; ring
    rw [form,hy,ite_eq_left ((ho i hi).trans hl),zero_mul,add_zero] at hh
    obtain ⟨v,hv,he⟩ := aux _ (form B i j (B j)) hh
    refine ⟨v,hv,by simpa [hy],p,rfl,Or.inr ⟨i,hi,?_⟩⟩
    rwa [form_add]
  refine ⟨Y j,hy,(by revert hy; exact (show ∀ z : R, z ≠ 0 → z+z ≠ 0 by decide) _),p,rfl,?_⟩
  rcases hp with hh|⟨i,hi,hh⟩
  · left; rw [form_add,mul_zero,add_zero]
    rwa [form,ite_eq_left hl] at hh
  right; refine ⟨i,hi,?_⟩
  rw [form_add]; rwa [form,ite_eq_left ((ho i hi).trans hl)] at hh

theorem carry {p : Last ℕ} {j : ℕ} (h : Valid (some p) j)
    (H : R) (Y : Col) (y : R) (hy : y ≠ 0) (hk : (graph B).keep p j y)
    (ht : test B (j+1) ((graph B).next j (some p) y) H Y)
    (hc : H + y * Y j = 0) (v : R) : update B j (some p) H Y y v := by
  obtain ⟨hl,ho⟩ := h p rfl
  simp only [Graph.next,hy,dite_false,hk,ite_true,test_some,form_start B j (j+1) le_rfl,
    hc,ne_eq,not_true_eq_false,false_or] at ht
  simp only [Graph.keep,Graph.clear,graph,Bool.and_eq_true,
    List.all_eq_true] at hk
  obtain ⟨⟨_,hold⟩,he⟩ := hk
  have he := of_decide_eq_true he
  have hold := fun i hi => of_decide_eq_true (hold i hi)
  obtain ⟨i,hi,hu⟩ := ht
  refine ⟨p,rfl,?_⟩
  rcases List.mem_cons.mp hi with rfl|hi
  · left
    rw [form,ite_eq_left hl] at hu
    rw [form_add]
    intro hn
    apply hu
    apply (mul_eq_zero.mp (show p.r * (form B p.loc j Y + Y j * form B p.loc j (B j)) = 0
      by linear_combination hn - hc + (Y j-v)*he)).resolve_left p.nz
  right
  refine ⟨i,hi,?_⟩
  rw [form,ite_eq_left ((ho _ hi).trans hl),hold i hi,mul_zero,add_zero] at hu
  rwa [form_add,hold i hi,mul_zero,add_zero]

theorem match_signal {p : Last ℕ} {j : ℕ}
    (H : R) (Y : Col) (y : R) (hk : (graph B).keep p j y = false)
    (ha : p.loc+1 ≠ j) (u v : R) (hu : u ≠ v) :
    update B j (some p) H Y y u ∨ update B j (some p) H Y y v := by
  by_contra! h
  have hh (t : R) (ht : ¬update B j (some p) H Y y t) :
      H + t*y + p.r*(form B p.loc j Y + t*form B p.loc j (B j)) = 0 ∧
      ∀ i ∈ p.old, form B i j Y + t*form B i j (B j) = 0 := by
    simpa [update,test_some,form_add] using ht
  obtain ⟨h1,h2⟩ := hh _ h.1
  obtain ⟨h3,h4⟩ := hh _ h.2
  have hb : y + p.r * form B p.loc j (B j) = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(y + p.r * form B p.loc j (B j)) = 0 by
      linear_combination h1 - h3)).resolve_left (sub_ne_zero.mpr hu)
  have he (i : ℕ) (hi : i ∈ p.old) : form B i j (B j) = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*form B i j (B j) = 0 by
      linear_combination h2 i hi - h4 i hi)).resolve_left (sub_ne_zero.mpr hu)
  simp [Graph.keep,Graph.clear,graph,ha,hb] at hk
  obtain ⟨i,hi,hu⟩ := hk
  simp [he _ hi] at hu

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
