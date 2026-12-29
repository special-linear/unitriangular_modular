module

public import ExactDiameters.Seven.StackCover
public import ExactDiameters.StackSetup
public import ExactDiameters.StackTen
public import ExactDiameters.StackEleven
public import ExactDiameters.StackTwelve
public import ExactDiameters.StackThirteen
public import ExactDiameters.Results.SixSeven
public import ExactDiameters.ProductChecks
meta import ExactDiameters.Representatives
meta import SevenStack

/-! # Exact diameter in size seven modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames.SizeSeven.Stack

theorem cover_7_mod_7 : Covers 6 7 35 (representativeKeys 7 7) := by
  have hk : representativeKeys 7 7 = keys7 := by native_decide
  rw [hk]
  have hz := correct_of_ready checkedSetup
  have hc : Ceiling 6 25 := fun b => diameter_le_iff.mp upper_6_mod_7 (FoldedSix.decode b)
  refine cover_of_lifts _ hz hc ?_ ?_ ?_ checkedThirteen
  · apply liftBand_sound hz (by decide) checkedTen
    intro i hl hu
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  · apply liftBand_sound hz (by decide) checkedEleven
    intro i hl hu
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  · apply liftBand_sound hz (by decide) checkedTwelve
    intro i hl hu
    simp only [List.mem_cons,List.not_mem_nil]
    omega

theorem upper_7_mod_7 : diameter 6 7 ≤ 34 :=
  diameter_le_of_cover cover_7_mod_7 products_7_mod_7

theorem diameter_7_mod_7 : diameter 6 7 = 34 :=
  le_antisymm upper_7_mod_7 lower_7_mod_7

end UnitriangularModularDiameter.Exact
