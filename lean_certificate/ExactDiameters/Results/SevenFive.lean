module

public import ExactDiameters.Frames.Reduction.FrameCover
public import ExactDiameters.Frames.Models.FrameSevenModel
public import ExactDiameters.SevenKernel
public import ExactDiameters.SevenBands
public import ExactDiameters.Lower

/-! # Exact diameter in size 7 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames

theorem cover_7_mod_5 : Covers 6 5 31 [] := by
  apply (SizeSeven.model 4).cover_of_check labels_7_5 (by decide) bands_7_5
  intro t hl hu
  simp only [List.mem_cons, List.not_mem_nil]
  omega

theorem upper_7_mod_5 : diameter 6 5 ≤ 30 :=
  diameter_le_of_empty_cover cover_7_mod_5

theorem diameter_7_mod_5 : diameter 6 5 = 30 :=
  le_antisymm upper_7_mod_5 lower_7_mod_5

end UnitriangularModularDiameter.Exact
