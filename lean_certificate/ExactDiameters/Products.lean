module

public import ExactDiameters.Representatives
import Mathlib.Data.Nat.Choose.Basic

/-!
# Checking positive word certificates

Compute each column by applying the letters from right to left. The verifier
checks the length and every strict upper entry against the requested key.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Products

open FixedModulus.Binary

set_option autoImplicit false

variable {d m : ℕ}

def column (m : ℕ) (j : Fin (d+1)) : Word d → Vector (ZMod m) (d+1)
  | [] => Vector.ofFn fun i => if i = j then 1 else 0
  | (c,s) :: w =>
    let v := column m j w
    v.set c.val (v[c.val] + ((s : ℤ) : ZMod m) * v[c.val+1])

theorem column_eq (w : Word d) (i j : Fin (d+1)) :
    (column m j w)[i.val] = matrix (w.eval m) i j := by
  induction w generalizing i with
  | nil =>
    change (column m j [])[i.val] = (1 : SquareMatrix d m) i j
    simp [column, Matrix.one_apply]
  | cons a w ih =>
    obtain ⟨c,s⟩ := a
    change (column m j ((c,s)::w))[i.val] = matrix (X c (s : ℤ) * Word.eval w m) i j
    rw [row_update, column, Vector.getElem_set]
    by_cases h : i = c.castSucc
    · subst i
      rw [← ih c.castSucc, ← ih c.succ]
      simp
    · have hne : c.val ≠ i.val := fun he => h (Fin.ext he.symm)
      rw [ite_eq_right hne, ite_eq_right h, add_zero, ih]

def digit (m a : ℕ) (i j : Fin (d+1)) : ZMod m :=
  ((a / m ^ (j.val * (j.val - 1) / 2 + i.val) : ℕ) : ZMod m)

/-- Compare every strict upper entry with the corresponding base-m digit. -/
def matchesKey (m a : ℕ) (w : Word d) : Bool :=
  (List.finRange (d+1)).all fun j =>
    let v := column m j w
    (List.finRange (d+1)).all fun i => decide (i < j → v[i.val] = digit m a i j)

theorem matchesKey_sound {a : ℕ} {w : Word d} (h : matchesKey m a w = true) :
    w.eval m = ofKey d m a := by
  apply ext_upper
  intro i j hij
  simp only [matchesKey, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  rw [← column_eq, ofKey, ofUpper_entry _ hij, h j i hij, Nat.choose_two_right]
  rfl

def readLetter (d : ℕ) (s : String) : Option (Fin d × ℤˣ) := do
  let z ← s.toInt?
  let j+1 := z.natAbs | none
  if h : j < d then return (⟨j,h⟩, if z < 0 then -1 else 1)
  else none

def check (d m k : ℕ) : Bool :=
  (representativeRows (d+1) m).all fun row =>
    match row.2.mapM (readLetter d) with
    | none => false
    | some w => decide (w.length ≤ k) && matchesKey m row.1 w

theorem check_sound {k : ℕ} (h : check d m k = true) :
    ShortProducts d m k (representativeKeys (d+1) m) := by
  intro a ha
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ha
  have ht := List.all_eq_true.mp h row hr
  split at ht
  · contradiction
  · obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp ht
    exact ⟨_, matchesKey_sound he, of_decide_eq_true hl⟩

end UnitriangularModularDiameter.Exact.Products
