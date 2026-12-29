module

public import ExactDiameters.CornerMasks

/-! # Factoring the gap pairing through runs of the first middle letter

A pair contributing to a middle corner consists of a signed first
letter followed by a signed second letter. Within one run of first
letters, the available following second letters are independent of
the chosen first letter. One coordinate per run therefore suffices. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

/-- Half-open intervals of consecutive first letters, ignoring signs. -/
def runs (w : Word 2) : List (ℕ × ℕ) :=
  ((List.range w.length).filter fun i =>
    (w[i]?.map Prod.fst == some 0) && (i == 0 || w[i-1]?.map Prod.fst != some 0)).map
    fun i => (i, i + ((w.drop i).takeWhile fun t => t.1 == 0).length)

abbrev rank (w : Word 2) := (runs w).length

def segment (w : Word 2) (i j : ℕ) : Word 2 := (w.drop i).take (j-i)

def afterGap (m : ℕ) (w : Word 2) : Features w m (rank w) := fun i k =>
  let t := (runs w).get k
  (entries m (segment w (max i.val t.1) t.2)).1

def beforeGap (m : ℕ) (w : Word 2) : Features w m (rank w) := fun j k =>
  let t := (runs w).get k
  (entries m (segment w t.2 j.val)).2.1

def factorCheck (m : ℕ) (w : Word 2) : Bool :=
  let left := Vector.ofFn fun i => Vector.ofFn (afterGap m w i)
  let right := Vector.ofFn fun j => Vector.ofFn (beforeGap m w j)
  (List.finRange (w.length+1)).all fun i =>
    (List.finRange (w.length+1)).all fun j =>
      (∑ k : Fin (rank w), left[i.val][k.val] * right[j.val][k.val]) ==
        (entries m (segment w i.val j.val)).2.2

def RunPairings (m : ℕ) (words : List (Word 2)) : Prop :=
  ∀ w ∈ words, PairsCorrectly (afterGap m w) (beforeGap m w)

theorem runPairings_of_check {m : ℕ} {words : List (Word 2)}
    (h : words.all (factorCheck m) = true) : RunPairings m words := by
  intro w hw i j
  have hc := List.all_eq_true.mp h w hw
  unfold factorCheck at hc
  have hi := List.all_eq_true.mp hc i (List.mem_finRange _)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange _)
  simp only [Vector.getElem_ofFn, beq_iff_eq] at hj
  rw [hj]
  split
  · rw [entries_eq]; rfl
  · rename_i hle
    have hz : j.val - i.val = 0 := Nat.sub_eq_zero_of_le (Fin.le_iff_val_le_val.mp (le_of_not_gt hle))
    simp [segment, hz, entries]

end UnitriangularModularDiameter.Exact.Insertion
