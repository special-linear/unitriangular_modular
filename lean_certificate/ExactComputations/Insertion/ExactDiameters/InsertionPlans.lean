module

public import ExactDiameters.RunPairing
import Mathlib.Tactic.FinCases

/-! # Building side tables from lists of gap powers

The search may propose a different collection of gap powers for
each triple. A proposal filed under the wrong triple is discarded.
The remaining checks concern only the corner masks. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m r : ℕ} {w : Word 2}

abbrev Plan (w : Word 2) (m : ℕ) := List (Gap w × ZMod m)

def Plan.record (S : Features w m 3) (T : Features w m r) : Plan w m → Record m r
  | [] => Record.empty m r
  | (i,x) :: tail => (Record.single S T i x).merge (Plan.record S T tail)

theorem Plan.valid (S : Features w m 3) (T : Features w m r) (p : Plan w m) :
    Record.Valid S T (Plan.record S T p) := by
  induction p with
  | nil => exact .empty
  | cons ix tail ih => exact .merge (.single ix.1 ix.2) ih

def suffixRow (m : ℕ) (w : Word 2) : Features w m 3 := fun i =>
  let t := entries m (w.drop i.val)
  ![1,t.1,t.2.2]

def prefixColumn (m : ℕ) (w : Word 2) : Features w m 3 := fun i =>
  let t := entries m (w.take i.val)
  ![t.2.2,t.2.1,1]

theorem suffixRow_eq (m : ℕ) (w : Word 2) : suffixRow m w = rowFeatures m w := by
  funext i j
  simp only [suffixRow, entries_eq, rowFeatures]
  fin_cases j <;> first | rfl | exact (matrix_diagonal _ _).symm

theorem prefixColumn_eq (m : ℕ) (w : Word 2) : prefixColumn m w = colFeatures m w := by
  funext i j
  simp only [prefixColumn, entries_eq, colFeatures]
  fin_cases j <;> first | rfl | exact (matrix_diagonal _ _).symm

def bucket (S : Features w m 3) (T : Features w m r)
    (plans : Side m → List (Plan w m)) (u : Side m) : List (Record m r) :=
  ((plans u).map (Plan.record S T)).filter fun p => decide (p.side = u)

theorem bucket_valid (S : Features w m 3) (T : Features w m r)
    (plans : Side m → List (Plan w m)) (u : Side m) :
    ∀ p ∈ bucket S T plans u, p.side = u ∧ Record.Valid S T p := by
  intro p hp
  obtain ⟨hm,he⟩ := List.mem_filter.mp hp
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  exact ⟨of_decide_eq_true he,Plan.valid S T a⟩

structure Proposals (m : ℕ) where
  word : Word 2
  rows : Side m → List (Plan word m)
  columns : Side m → List (Plan word m)

def Proposals.table (p : Proposals m) : Table m where
  word := p.word
  rank := rank p.word
  left := afterGap m p.word
  right := beforeGap m p.word
  rows := bucket (suffixRow m p.word) (afterGap m p.word) p.rows
  columns := bucket (prefixColumn m p.word) (beforeGap m p.word) p.columns

theorem Proposals.sound {words : List (Word 2)} (h : RunPairings m words)
    {x : Middle m} {p : Proposals m} (hw : p.word ∈ words) (hx : entries m p.word = x) :
    p.table.Sound words x := by
  refine ⟨hw,hx,h p.word hw,?_,?_⟩
  · simp only [table, suffixRow_eq]
    exact bucket_valid _ _ _
  · simp only [table, prefixColumn_eq]
    exact bucket_valid _ _ _

/-- Only the choice of gap powers remains. Their realized entries,
charges and corner contributions are computed by the table. -/
def PlanCoverage (m : ℕ) (words : List (Word 2)) : Prop :=
  ∀ x : Middle m, ordered x → ∃ ps : List (Proposals m),
    (∀ p ∈ ps, p.word ∈ words ∧ entries m p.word = x) ∧
    ∀ u v, Canonical u → Canonical v →
      cornerMask (ps.map Proposals.table) u v = 2^m - 1

theorem masks_of_plans {words : List (Word 2)}
    (h : RunPairings m words) (plans : PlanCoverage m words) : FullMasks m words := by
  intro x hx
  obtain ⟨ps,hw,hm⟩ := plans x hx
  refine ⟨_,?_,hm⟩
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact Proposals.sound h (hw p hp).1 (hw p hp).2

end UnitriangularModularDiameter.Exact.Insertion
