module

public import ExactDiameters.InsertionFormula
public import ExactDiameters.Normalization
import Mathlib.Tactic.FinCases

/-! # Short words for normalized three-by-three middle blocks -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m : ℕ}

/-- Lowercase letters are positive, uppercase letters negative. -/
def middleLetter : Char → Option (Fin 2 × ℤˣ)
  | 'b' => some (0, 1)
  | 'B' => some (0, -1)
  | 'c' => some (1, 1)
  | 'C' => some (1, -1)
  | _ => none

/-- Each line starts with the three middle entries. Membership alone never
certifies those entries, which are required explicitly by `Fits.middle`. -/
def middleWords (s : String) : List (Word 2) :=
  (s.splitOn "\n").flatMap fun line =>
    ((line.trimAscii.toString.splitOn " ").drop 3).filterMap fun word =>
      word.toList.mapM middleLetter

def words17 := middleWords (include_str "certificates/Middle17.txt")
def words18 := middleWords (include_str "certificates/Middle18.txt")
def words19 := middleWords (include_str "certificates/Middle19.txt")
def words20 := middleWords (include_str "certificates/Middle20.txt")

#guard [words17.length, words18.length, words19.length, words20.length] == [9105,4342,5444,5388]

abbrev Middle (m : ℕ) := ZMod m × ZMod m × ZMod m

/-- Prepending a letter changes one adjacent entry. A letter of color
zero also changes the corner by the signed second adjacent entry. -/
def entries (m : ℕ) : Word 2 → Middle m
  | [] => (0,0,0)
  | (i,t)::w =>
    let (b,c,h) := entries m w
    let s := ((t : ℤ) : ZMod m)
    if i = 0 then (b+s,c,h+s*c) else (b,c+s,h)

theorem entries_eq (w : Word 2) :
    entries m w =
      (matrix (w.eval m) 0 1, matrix (w.eval m) 1 2, matrix (w.eval m) 0 2) := by
  induction w with
  | nil =>
    change ((0,0,0) : Middle m) =
      ((1 : SquareMatrix 2 m) 0 1, (1 : SquareMatrix 2 m) 1 2, (1 : SquareMatrix 2 m) 0 2)
    simp
  | cons l w ih =>
    obtain ⟨i,t⟩ := l
    rw [entries, ih]
    let g := FixedModulus.Binary.X i (t : ℤ) * Word.eval w m
    change _ = (matrix g 0 1, matrix g 1 2, matrix g 0 2)
    fin_cases i <;> simp +decide [g, row_update, matrix_diagonal]

def ordered (x : Middle m) : Prop :=
  x.1.val ≤ x.2.1.val ∧ x.2.1.val ≤ q m ∧ x.2.2.val ≤ (x.1*x.2.1-x.2.2).val

instance (x : Middle m) : Decidable (ordered x) := by unfold ordered; infer_instance

/-- Only one short word per middle block is needed when both outer
powers can be inserted at a single gap each. -/
def ShortMiddle (m : ℕ) (words : List (Word 2)) : Prop :=
  ∀ x : Middle m, ordered x → ∃ w ∈ words, w.length ≤ 2*q m ∧ entries m w = x

def middleCheck (k : ℕ) (words : List (Word 2)) : Bool :=
  let keys := (words.filter (fun w => decide (w.length ≤ 2*q (k+1)))).map (entries (k+1))
  let r : List (ZMod (k+1)) := List.finRange (k+1)
  r.all fun b => r.all fun c => r.all fun h =>
    !decide (ordered (m := k+1) (b,c,h)) || keys.contains (b,c,h)

theorem middleCheck_sound {k : ℕ} {words : List (Word 2)}
    (hc : middleCheck k words = true) : ShortMiddle (k+1) words := by
  rintro ⟨b,c,h⟩ hx
  have mem (x : ZMod (k+1)) : x ∈ (List.finRange (k+1) : List (ZMod (k+1))) :=
    List.mem_finRange _
  have hb := List.all_eq_true.mp hc b (mem b)
  have hc' := List.all_eq_true.mp hb c (mem c)
  have ht := List.all_eq_true.mp hc' h (mem h)
  simp [hx] at ht
  obtain ⟨w,⟨hw,hl⟩,he⟩ := ht
  exact ⟨w,hw,hl,he⟩

theorem middle_of_entries {g : Unitriangular 4 m} {w : Word 2}
    (h : entries m w = (matrix g 1 2, matrix g 2 3, matrix g 1 3)) :
    ∀ i j : Fin 3, matrix g i.succ.castSucc j.succ.castSucc = matrix (w.eval m) i j := by
  rw [entries_eq, Prod.mk.injEq, Prod.mk.injEq] at h
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · fin_cases i <;> fin_cases j <;>
      first | exact h.1.symm | exact h.2.1.symm | exact h.2.2.symm | exact ((by decide : ¬ _) hij).elim
  · rw [matrix_diagonal, matrix_diagonal]
  · rw [matrix_of_lt _ (by simpa using hij : j.succ.castSucc < i.succ.castSucc), matrix_of_lt _ hij]

end UnitriangularModularDiameter.Exact.Insertion
