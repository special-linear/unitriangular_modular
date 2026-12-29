module

public import ExactDiameters.OuterSigns
import Mathlib.Tactic.Ring

/-! # Independent insertion records and the corner pairing

For a fixed middle word the corner is a bilinear form on gap powers.
A factorization of its matrix gives each side a short vector. Any such
factorization suffices, provided it agrees on single pairs of gaps.
Records can be added, discarded, or replaced by cheaper records with
the same entries and vector. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m r : ℕ} {w : Word 2}

abbrev Features (w : Word 2) (m r : ℕ) := Gap w → Fin r → ZMod m

def accumulate {s : ℕ} (f : Features w m s) (a : Gap w → ZMod m) : Fin s → ZMod m :=
  fun k => ∑ i, a i * f i k

def rowFeatures (m : ℕ) (w : Word 2) : Features w m 3 :=
  fun i j => matrix (Word.eval (w.drop i.val) m) 0 j

def colFeatures (m : ℕ) (w : Word 2) : Features w m 3 :=
  fun j i => matrix (Word.eval (w.take j.val) m) i 2

def PairsCorrectly (L R : Features w m r) : Prop :=
  ∀ i j, (∑ k, L i k * R j k) = if i < j then between m w i j 0 2 else 0

/-- Checking individual gap pairs suffices for arbitrary powers, even
when several powers were assigned to the same gap. -/
theorem corner_pairing {L R : Features w m r} (h : PairsCorrectly L R)
    (a b : Gap w → ZMod m) :
    (∑ k, accumulate L a k * accumulate R b k) = corner w a b := by
  simp only [accumulate, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ k, a i * L i k * (b j * R j k) =
    a i * b j * (L i k * R j k) from fun k => by ring]
  rw [← Finset.mul_sum, h i j]
  split <;> simp

structure Record (m r : ℕ) where
  side : Side m
  vector : Fin r → ZMod m
  cost : ℕ

namespace Record

def empty (m r : ℕ) : Record m r := ⟨0,0,0⟩

def single (S : Features w m 3) (T : Features w m r) (i : Gap w) (x : ZMod m) :
    Record m r :=
  ⟨fun j => x * S i j, fun k => x * T i k, x.valMinAbs.natAbs⟩

def merge (p q : Record m r) : Record m r :=
  ⟨p.side + q.side, p.vector + q.vector, p.cost + q.cost⟩

/-- A record remembers no gap powers. Validity traces it back to
single insertions with the stated total charge. -/
inductive Valid (S : Features w m 3) (T : Features w m r) : Record m r → Prop where
  | empty : Valid S T (Record.empty m r)
  | single (i : Gap w) (x : ZMod m) : Valid S T (Record.single S T i x)
  | merge {p q} : Valid S T p → Valid S T q → Valid S T (Record.merge p q)

private theorem add_accumulate {s : ℕ} (T : Features w m s) (a b : Gap w → ZMod m) :
    accumulate T (a+b) = accumulate T a + accumulate T b := by
  funext k
  simp [accumulate, add_mul, Finset.sum_add_distrib]

theorem Valid.realize {S : Features w m 3} {T : Features w m r} {p : Record m r}
    (h : Valid S T p) :
    ∃ a : Gap w → ZMod m, accumulate S a = p.side ∧ accumulate T a = p.vector ∧
      (∑ i, (a i).valMinAbs.natAbs) ≤ p.cost := by
  induction h with
  | empty =>
    refine ⟨0,?_,?_,?_⟩
    · funext j; simp [accumulate, Record.empty]
    · funext j; simp [accumulate, Record.empty]
    · simp
  | single i x =>
    refine ⟨fun j => if j = i then x else 0,?_,?_,?_⟩
    · funext j; simp [accumulate, Record.single, ite_mul]
    · funext j; simp [accumulate, Record.single, ite_mul]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [Record.single]
      · intro j _ hj
        simp [hj]
  | merge hp hq ihp ihq =>
    obtain ⟨a,hs,ht,ha⟩ := ihp
    obtain ⟨b,hs',ht',hb⟩ := ihq
    refine ⟨a+b,by rw [add_accumulate,hs,hs']; rfl,by rw [add_accumulate,ht,ht']; rfl,?_⟩
    refine le_trans ?_ (Nat.add_le_add ha hb)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (ZMod.natAbs_valMinAbs_add_le (a i) (b i)).trans (Int.natAbs_add_le _ _)

end Record

/-- Each permitted pair gives one achievable corner, with all costs
including the middle word charged only once. -/
theorem attain_pair {words : List (Word 2)} (hw : w ∈ words) {L R : Features w m r}
    (correct : PairsCorrectly L R) {p t : Record m r}
    (hp : Record.Valid (rowFeatures m w) L p) (ht : Record.Valid (colFeatures m w) R t)
    (hc : w.length + (p.cost + t.cost) ≤ 4*q m) :
    Attains words (entries m w) p.side t.side (∑ k, p.vector k * t.vector k) := by
  obtain ⟨a,ha,hl,ca⟩ := hp.realize
  obtain ⟨b,hb,hr,cb⟩ := ht.realize
  refine ⟨w, hw, rfl, a, b, ha, hb, ?_, ?_⟩
  · rw [← hl, ← hr, corner_pairing correct]
  · rw [cost, Finset.sum_add_distrib]
    exact (Nat.add_le_add_left (Nat.add_le_add ca cb) _).trans hc

end UnitriangularModularDiameter.Exact.Insertion
