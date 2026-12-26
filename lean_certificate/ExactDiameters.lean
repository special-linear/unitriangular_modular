module

public import ExactDiameters.Sweeps
public import ExactDiameters.Insertion
public import ExactDiameters.Lower
public import ExactDiameters.Upper

/-!
# Exact diameters for small unitriangular groups

In `diameter_n_mod_m`, n is the matrix size. The first argument of
`diameter` is n − 1, the number of adjacent generators. The metric gives
cost one to each generator and its inverse.

These statements depend on open coverage and shorter-word exclusions.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

/-! ## Size 5 -/

theorem diameter_5_mod_17 : diameter 4 17 = 32 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_17

theorem diameter_5_mod_18 : diameter 4 18 = 36 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_18

theorem diameter_5_mod_19 : diameter 4 19 = 36 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_19

theorem diameter_5_mod_20 : diameter 4 20 = 40 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_20

/-! ## Size 6 -/

theorem diameter_6_mod_7 : diameter 5 7 = 25 :=
  le_antisymm upper_6_mod_7 lower_6_mod_7

theorem diameter_6_mod_8 : diameter 5 8 = 28 :=
  le_antisymm upper_6_mod_8 lower_6_mod_8

theorem diameter_6_mod_9 : diameter 5 9 = 27 :=
  le_antisymm upper_6_mod_9 lower_6_mod_9

theorem diameter_6_mod_10 : diameter 5 10 = 32 :=
  le_antisymm upper_6_mod_10 lower_6_mod_10

theorem diameter_6_mod_11 : diameter 5 11 = 30 :=
  le_antisymm upper_6_mod_11 lower_6_mod_11

theorem diameter_6_mod_12 : diameter 5 12 = 34 :=
  le_antisymm upper_6_mod_12 lower_6_mod_12

/-! ## Size 7 -/

theorem diameter_7_mod_4 : diameter 6 4 = 30 :=
  le_antisymm upper_7_mod_4 lower_7_mod_4

theorem diameter_7_mod_5 : diameter 6 5 = 30 :=
  le_antisymm upper_7_mod_5 lower_7_mod_5

theorem diameter_7_mod_6 : diameter 6 6 = 34 :=
  le_antisymm upper_7_mod_6 lower_7_mod_6

theorem diameter_7_mod_7 : diameter 6 7 = 34 :=
  le_antisymm upper_7_mod_7 lower_7_mod_7

/-! ## Size 8 -/

theorem diameter_8_mod_3 : diameter 7 3 = 32 :=
  le_antisymm upper_8_mod_3 lower_8_mod_3

theorem diameter_8_mod_4 : diameter 7 4 = 38 :=
  le_antisymm upper_8_mod_4 lower_8_mod_4

theorem diameter_8_mod_5 : diameter 7 5 = 38 :=
  le_antisymm upper_8_mod_5 lower_8_mod_5

/-! ## Size 9 -/

theorem diameter_9_mod_2 : diameter 8 2 = 43 :=
  le_antisymm upper_9_mod_2 lower_9_mod_2

theorem diameter_9_mod_3 : diameter 8 3 = 40 :=
  le_antisymm upper_9_mod_3 lower_9_mod_3

/-! ## Size 10 -/

theorem diameter_10_mod_2 : diameter 9 2 = 53 :=
  le_antisymm upper_10_mod_2 lower_10_mod_2

/-! ## Size 11 -/

theorem diameter_11_mod_2 : diameter 10 2 = 64 :=
  le_antisymm upper_11_mod_2 lower_11_mod_2

end UnitriangularModularDiameter.Exact
