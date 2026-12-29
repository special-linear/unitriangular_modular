module

public import MixedColumns
meta import MixedColumns
public import ExactDiameters.Exclusions.FirstSigns
public import ExactDiameters.Coordinates
meta import ExactDiameters.Exclusions.Shortlex

/-! # Distance bounds from the mixed-modulus projection

Each projected edge is a change of one mixed-radix digit. Testing both
signs in the quotient accounts for all choices of row representatives.
Only the inequalities along edges and the value at zero are needed. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.MixedColumns

open FixedModulus FixedModulus.Binary

set_option autoImplicit false

abbrev G := Unitriangular 6 6
abbrev Rows := Fin 7 → Row

def shape (i : ℕ) (x : Row) : Prop :=
  (i = 4 → x.2.2 = 1) ∧ (i = 5 → x.1 = 1 ∧ x.2.2 = 0) ∧ (i = 6 → x = (0,1,0))

instance (i : ℕ) (x : Row) : Decidable (shape i x) := by unfold shape; infer_instance

structure Sound : Prop where
  digit : ∀ (i : Fin 7) (x : Row), code i.val x < radix i.val
  step : ∀ (i : Color) (x y : Row) (s : R), shape i.val x → shape (i.val+1) y →
    s = 1 ∨ s = -1 → ∃ b : Bool, code i.val (add x y s) =
      changeRow i.val (code i.val x) (code (i.val+1) y) (if b then -1 else 1)

theorem checkedEncoding : Sound := by
  constructor <;> native_decide

end UnitriangularModularDiameter.Exact.MixedColumns
