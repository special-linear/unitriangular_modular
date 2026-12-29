module

public import ExactDiameters.Bands.QuarticCover
public import ExactDiameters.Bands.QuarticArithmetic
public import ExactDiameters.QuarticMiddle
public import ExactDiameters.QuarticEdges
public import ExactDiameters.QuarticEight
public import ExactDiameters.QuarticTen
public import ExactDiameters.QuarticNine

/-! # Exact diameter in size eight modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames.Relay.Cluster

theorem cover_8_mod_4 : Covers 7 4 39 [] :=
  cover_quartic_of_checks (quartic_append quarticEdges
    (quartic_append quarticEight (quartic_append (by rw [← wordCheck_eq]; exact quarticTen)
      (by rw [← wordCheck_eq]; exact quarticNine)))) middle_8_4

theorem upper_8_mod_4 : diameter 7 4 ≤ 38 :=
  diameter_le_of_empty_cover cover_8_mod_4

theorem diameter_8_mod_4 : diameter 7 4 = 38 :=
  le_antisymm upper_8_mod_4 lower_8_mod_4

end UnitriangularModularDiameter.Exact
