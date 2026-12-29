module

public import ExactDiameters.Frames.Reduction.FrameCover
public import ExactDiameters.Frames.Models.FrameEightModel
public import ExactDiameters.EightKernel
public import ExactDiameters.EightBands
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
public import ExactDiameters.ProductChecks
public import ExactDiameters.Lower

/-! # Exact diameter in size 8 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames

theorem cover_8_mod_3 : Covers 7 3 33 (representativeKeys 8 3) := by
  have hk : representativeKeys 8 3 = [1705166890128,1705167421569] := by native_decide
  rw [hk]
  apply (SizeEight.model 2).cover_of_check labels_8_3 (by decide) bands_8_3
  intro t hl hu
  simp only [List.mem_cons, List.not_mem_nil]
  omega

theorem upper_8_mod_3 : diameter 7 3 ≤ 32 :=
  diameter_le_of_cover cover_8_mod_3 products_8_mod_3

theorem diameter_8_mod_3 : diameter 7 3 = 32 :=
  le_antisymm upper_8_mod_3 lower_8_mod_3

end UnitriangularModularDiameter.Exact
