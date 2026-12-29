module

public import BlockColumns
meta import BlockColumns
public import ExactDiameters.Exclusions.FirstSigns
public import ExactDiameters.Coordinates
meta import ExactDiameters.Exclusions.Shortlex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The row and column actions on the normalized rectangle -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BlockColumns

open Fin.CommRing

set_option autoImplicit false

theorem digit : ∀ x : Triple, code x < 36 := by native_decide

/-- Each row may be negated independently, so the representative move
may require the other sign. -/
theorem signed_row : ∀ (x y : Triple) (s : R), s = 1 ∨ s = -1 →
    ∃ n : Bool, code (add x y s) =
      code (add (unpack (code x)) (unpack (code y)) (sign n)) := by
  native_decide

/-- A column operation commutes with negating any of the rows. -/
theorem signed_column : ∀ (x : Triple) (n l : Bool),
    code (shear x (sign n) l) = code (shear (unpack (code x)) (sign n) l) := by
  native_decide

def parityBits (x y z : R) : ℕ := x.val % 2 + 2*(y.val % 2) + 4*(z.val % 2)

private theorem bits_step : ∀ (x y z s : R) (i : Color), s = 1 ∨ s = -1 →
    parityBits (if i = 5 then x+s else x) (if i = 6 then y+s else y)
      (if i = 3 then z+s else z) = toggle (parityBits x y z) i.val := by
  native_decide

theorem bits_left (b : Entries) (i : Color) (s : R) (hs : s = 1 ∨ s = -1) :
    bits (left b s i) = toggle (bits b) i.val := by
  have h := bits_step b.a56 b.a67 b.a34 s i hs
  fin_cases i <;> exact h

theorem bits_lt (b : Entries) : bits b < 8 := by unfold bits; omega

/-- On the first five colors only the selected row changes. The extra
row (1,0,0) accounts for adding the first row of the triangular block. -/
theorem row_left (b : Entries) (i : Fin 5) (s : R) :
    row (left b s ⟨i.val,by omega⟩) i.castSucc =
      add (row b i.castSucc) (row b i.succ) s := by
  fin_cases i <;> simp [Fin.castSucc, Fin.succ, row, normalized, left, add] <;> ring_nf <;> simp

theorem shear_left (b : Entries) (s : R) (l : Bool) (i : Fin 5) :
    row (left b s (if l then 6 else 5)) i.castSucc =
      shear (row b i.castSucc) s l := by
  cases l <;> fin_cases i <;> simp [Fin.castSucc, row, normalized, left, shear] <;> ring_nf <;> simp

end UnitriangularModularDiameter.Exact.BlockColumns
