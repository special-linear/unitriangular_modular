module

public import ExactDiameters.Exclusions.BlockEncoding
import Mathlib.Tactic.FinCases

/-! # Indexing the normalized rectangle and its neighbors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BlockColumns

set_option autoImplicit false

private def base (b : Entries) : ℕ := key b % blockSize

theorem key_lt (b : Entries) : key b < size := by
  have h := bits_lt b
  have h0 := digit (row b 0)
  have h1 := digit (row b 1)
  have h2 := digit (row b 2)
  have h3 := digit (row b 3)
  have h4 := digit (row b 4)
  unfold key join size blockSize
  omega

private theorem high (b : Entries) : key b / blockSize = bits b := by
  have h0 := digit (row b 0)
  have h1 := digit (row b 1)
  have h2 := digit (row b 2)
  have h3 := digit (row b 3)
  have h4 := digit (row b 4)
  unfold key join blockSize
  omega

private theorem low (b : Entries) : base b =
    code (row b 0) + 36*code (row b 1) + 1296*code (row b 2) +
      46656*code (row b 3) + 1679616*code (row b 4) := by
  have h0 := digit (row b 0)
  have h1 := digit (row b 1)
  have h2 := digit (row b 2)
  have h3 := digit (row b 3)
  have h4 := digit (row b 4)
  unfold base key join blockSize
  omega

private theorem place (b : Entries) (i : Fin 5) :
    let a := base b / weight i.val
    a % 36 = code (row b i.castSucc) ∧
      ((if i.val = 4 then a + 36 else a) / 36) % 36 = code (row b i.succ) := by
  have h0 := digit (row b 0)
  have h1 := digit (row b 1)
  have h2 := digit (row b 2)
  have h3 := digit (row b 3)
  have h4 := digit (row b 4)
  have hl := low b
  fin_cases i
  · change base b / 1 % 36 = code (row b 0) ∧
        base b / 1 / 36 % 36 = code (row b 1)
    omega
  · change base b / 36 % 36 = code (row b 1) ∧
        base b / 36 / 36 % 36 = code (row b 2)
    omega
  · change base b / 1296 % 36 = code (row b 2) ∧
        base b / 1296 / 36 % 36 = code (row b 3)
    omega
  · change base b / 46656 % 36 = code (row b 3) ∧
        base b / 46656 / 36 % 36 = code (row b 4)
    omega
  · change base b / 1679616 % 36 = code (row b 4) ∧
        (base b / 1679616 + 36) / 36 % 36 = 1
    omega

private theorem lookup (n : Bool) (i : Fin 5) (j : ℕ) :
    (table n).rows[i.val][j%1296] =
      weight i.val * code (add (unpack (j%36)) (unpack (j/36%36)) (sign n)) := by
  have h : j % 1296 % 36 = j % 36 := by omega
  have g : j % 1296 / 36 = j / 36 % 36 := by omega
  cases n <;> simp only [table, Bool.false_eq_true, ↓reduceIte, positive, negative,
    buildTable, Vector.getElem_ofFn, h, g]

private theorem replace_row (b : Entries) (s : R) (i : Fin 5) :
    let b' := left b s ⟨i.val,by omega⟩
    key b' = base b - weight i.val * code (row b i.castSucc) +
      weight i.val * code (row b' i.castSucc) + blockSize * bits b' := by
  dsimp only
  rw [low]
  fin_cases i <;>
    simp [key, join, weight, Fin.castSucc, left, row, normalized] <;> omega

private theorem row_neighbor (b : Entries) (s : R) (hs : s = 1 ∨ s = -1) (i : Fin 5) :
    ∃ n : Bool, key (left b s ⟨i.val,by omega⟩) = jump (key b) ⟨i.val,by omega⟩ n := by
  obtain ⟨n,hn⟩ := signed_row (row b i.castSucc) (row b i.succ) s hs
  obtain ⟨hx,hy⟩ := place b i
  let a := base b / weight i.val
  let j := if i.val = 4 then a + 36 else a
  have hj : j % 36 = code (row b i.castSucc) := by
    change a % 36 = _ at hx
    unfold j
    split <;> omega
  refine ⟨n, ?_⟩
  rw [replace_row b s i, row_left, hn, bits_left _ _ _ hs]
  simp only [jump, dite_eq_left i.isLt, high]
  change _ = base b - weight i.val * (a%36) +
    (table n).rows[i.val][j%1296] + blockSize * toggle (bits b) i.val
  rw [lookup, hj, show j / 36 % 36 = _ from hy, show a % 36 = _ from hx]

private def cols (n l : Bool) : Vector ℕ 36 :=
  if l then (table n).third else (table n).second

private theorem column_lookup (b : Entries) (n l : Bool) (i : Fin 5) :
    (cols n l)[base b / weight i.val % 36] =
      code (row (left b (sign n) (if l then 6 else 5)) i.castSucc) := by
  rw [shear_left, signed_column]
  cases n <;> cases l <;>
    simp only [cols, table, positive, negative, Bool.false_eq_true, ↓reduceIte,
      buildTable, Vector.getElem_ofFn, (place b i).1]

private theorem column_neighbor (b : Entries) (n l : Bool) :
    let i : Color := if l then 6 else 5
    key (left b (sign n) i) = jump (key b) i n := by
  intro i
  have hs : sign n = 1 ∨ sign n = -1 := by cases n <;> decide
  have hi : ¬ i.val < 5 := by unfold i; split <;> decide
  rw [key, bits_left _ _ _ hs]
  simp only [jump, dite_eq_right hi, high]
  have ht : (if i.val = 6 then (table n).third else (table n).second) = cols n l := by
    unfold i
    cases l <;> rfl
  rw [ht]
  have hj : i = (if l then 6 else 5) := rfl
  rw [hj]
  congr 1
  · have h := (column_lookup b n l 0).symm
    simp only [show weight (0 : Fin 5).val = 1 by rfl, Nat.div_one] at h
    exact h
  · exact (column_lookup b n l 1).symm
  · exact (column_lookup b n l 2).symm
  · exact (column_lookup b n l 3).symm
  · exact (column_lookup b n l 4).symm

theorem neighbor (b : Entries) (s : R) (hs : s = 1 ∨ s = -1) (i : Color) :
    ∃ n : Bool, key (left b s i) = jump (key b) i n := by
  by_cases h : i.val < 5
  · exact row_neighbor b s hs ⟨i.val,h⟩
  obtain ⟨n,rfl⟩ : ∃ n : Bool, s = sign n := by
    rcases hs with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  refine ⟨n, ?_⟩
  rcases (show i = 5 ∨ i = 6 by fin_cases i <;> first | decide | exact (h (by decide)).elim) with rfl | rfl
  · exact column_neighbor b n false
  · exact column_neighbor b n true

end UnitriangularModularDiameter.Exact.BlockColumns
