module

public import ExactDiameters.MiddleWords
import Mathlib.Tactic.FinCases

/-! # Independent outer signs and the two extreme gaps

The first outer generator can be put after the entire middle word, and
the last before it. This realizes arbitrary adjacent end entries without
creating any higher outer entries. For the remaining cases we may negate
the row and column independently, transporting the corner accordingly. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m : ℕ}

abbrev Side (m : ℕ) := Fin 3 → ZMod m

def rowSum (w : Word 2) (a : Gap w → ZMod m) : Side m :=
  fun j => ∑ i, a i * matrix (Word.eval (w.drop i.val) m) 0 j

def colSum (w : Word 2) (b : Gap w → ZMod m) : Side m :=
  fun i => ∑ j, b j * matrix (Word.eval (w.take j.val) m) i 2

/-- All entries are specified independently, without a matrix parameter. -/
def Attains (words : List (Word 2)) (x : Middle m) (u v : Side m) (z : ZMod m) : Prop :=
  ∃ w ∈ words, entries m w = x ∧ ∃ a b : Gap w → ZMod m,
    rowSum w a = u ∧ colSum w b = v ∧ corner w a b = z ∧ cost w a b ≤ 4*q m

def SimpleEnds (u v : Side m) (z : ZMod m) : Prop :=
  u 1 = 0 ∧ u 2 = 0 ∧ v 0 = 0 ∧ v 1 = 0 ∧ z = 0

variable {words : List (Word 2)} {x : Middle m} {u v : Side m} {z : ZMod m}

theorem simple_ends [NeZero m] (h : ShortMiddle m words) (hx : ordered x)
    (hs : SimpleEnds u v z) : Attains words x u v z := by
  obtain ⟨w,hw,hl,he⟩ := h x hx
  obtain ⟨hu₁,hu₂,hv₀,hv₁,rfl⟩ := hs
  let l := Fin.last w.length
  let a : Gap w → ZMod m := fun i => if i = l then u 0 else 0
  let b : Gap w → ZMod m := fun i => if i = 0 then v 2 else 0
  refine ⟨w,hw,he,a,b,?_,?_,?_,?_⟩
  · funext j
    simp only [rowSum, a, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change u 0 * matrix (Word.eval (w.drop w.length) m) 0 j = _
    rw [List.drop_length]
    change u 0 * (1 : SquareMatrix 2 m) 0 j = _
    fin_cases j <;> simp +decide [hu₁,hu₂,Matrix.one_apply]
  · funext i
    simp only [colSum, b, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change v 2 * (1 : SquareMatrix 2 m) i 2 = _
    fin_cases i <;> simp +decide [hv₀,hv₁,Matrix.one_apply]
  · apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · simp [hj]
    · simp [b,hj]
  · have ha : ∑ i, (a i).valMinAbs.natAbs = (u 0).valMinAbs.natAbs := by
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
      · simp [a]
      · intro i _ hi
        simp [a,hi]
    have hb : ∑ i, (b i).valMinAbs.natAbs = (v 2).valMinAbs.natAbs := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
      · simp [b]
      · intro i _ hi
        simp [b,hi]
    rw [cost, Finset.sum_add_distrib, ha, hb]
    have hu : (u 0).valMinAbs.natAbs ≤ q m := ZMod.natAbs_valMinAbs_le _
    have hv : (v 2).valMinAbs.natAbs ≤ q m := ZMod.natAbs_valMinAbs_le _
    omega

theorem Attains.neg_row [NeZero m] (h : Attains words x u v z) :
    Attains words x (-u) v (-z) := by
  obtain ⟨w,hw,he,a,b,rfl,rfl,rfl,hl⟩ := h
  refine ⟨w,hw,he,-a,b,?_,rfl,?_,?_⟩
  · funext j
    simp [rowSum, Finset.sum_neg_distrib]
  · rw [corner, corner, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  · simpa [cost, ZMod.natAbs_valMinAbs_neg] using hl

theorem Attains.neg_column [NeZero m] (h : Attains words x u v z) :
    Attains words x u (-v) (-z) := by
  obtain ⟨w,hw,he,a,b,rfl,rfl,rfl,hl⟩ := h
  refine ⟨w,hw,he,a,-b,rfl,?_,?_,?_⟩
  · funext j
    simp [colSum, Finset.sum_neg_distrib]
  · rw [corner, corner, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  · simpa [cost, ZMod.natAbs_valMinAbs_neg] using hl

/-- A side and its negative have the same insertion cost. Compare all
three digits so that a tie in one coordinate need not keep both signs. -/
def sideKey (u : Side m) : ℕ := (u 0).val + m * ((u 1).val + m * (u 2).val)

def Canonical (u : Side m) : Prop := sideKey u ≤ sideKey (-u)

def Remaining (m : ℕ) (words : List (Word 2)) : Prop :=
  ∀ x : Middle m, ordered x → ∀ u v : Side m, Canonical u → Canonical v →
    ∀ z, ¬SimpleEnds u v z → Attains words x u v z

private theorem canonical_or (u : Side m) : Canonical u ∨ Canonical (-u) := by
  unfold Canonical
  rw [neg_neg]
  exact le_total _ _

theorem attain_all [NeZero m] (h : ShortMiddle m words) (rest : Remaining m words)
    (hx : ordered x) (u v : Side m) (z : ZMod m) : Attains words x u v z := by
  have both (u v : Side m) (z : ZMod m) (hu : Canonical u) (hv : Canonical v) :
      Attains words x u v z := by
    by_cases hs : SimpleEnds u v z
    · exact simple_ends h hx hs
    exact rest x hx u v hu hv z hs
  have left (u : Side m) (z : ZMod m) (hu : Canonical u) : Attains words x u v z := by
    rcases canonical_or v with hv | hv
    · exact both u v z hu hv
    simpa using (both u (-v) (-z) hu hv).neg_column
  rcases canonical_or u with hu | hu
  · exact left u z hu
  simpa using (left (-u) (-z) hu).neg_row

end UnitriangularModularDiameter.Exact.Insertion
