module

public import ExactDiameters.Seven.CompositeFactors
public import ExactDiameters.CompositeCheck
public import ExactDiameters.Lower

/-! # Exact diameter in size seven modulo six -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames.SizeSeven.Stack

theorem cover_7_mod_6 : Covers 6 6 35 [] := by
  apply composite_cover ((checkFast_eq _ _ _).symm.trans checkedComposite)
  intro t hl hu
  simp only [List.mem_cons,List.not_mem_nil]
  omega

theorem upper_7_mod_6 : diameter 6 6 ≤ 34 :=
  diameter_le_of_empty_cover cover_7_mod_6

theorem diameter_7_mod_6 : diameter 6 6 = 34 :=
  le_antisymm upper_7_mod_6 lower_7_mod_6

end UnitriangularModularDiameter.Exact
