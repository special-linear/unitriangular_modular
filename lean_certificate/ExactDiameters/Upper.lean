module

public import ExactDiameters.ProductChecks
public import ExactDiameters.EndEntries
meta import ExactDiameters.EndEntries

/-!
# Coverage of the high-distance cases

For an empty list the coverage claim excludes the tested level directly.
For a nonempty list every matrix passing the distance and parity threshold
must have a representative on the list. Short products close these cases
except in size six modulo ten, where a pair of vanishing entries suffices.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

theorem cover_6_mod_7 : Covers 5 7 26 (representativeKeys 6 7) := by sorry

theorem upper_6_mod_7 : diameter 5 7 ≤ 25 :=
  diameter_le_of_cover cover_6_mod_7 products_6_mod_7

theorem cover_6_mod_8 : Covers 5 8 29 (representativeKeys 6 8) := by sorry

theorem upper_6_mod_8 : diameter 5 8 ≤ 28 :=
  diameter_le_of_cover cover_6_mod_8 products_6_mod_8

theorem cover_6_mod_9 : Covers 5 9 28 (representativeKeys 6 9) := by sorry

theorem upper_6_mod_9 : diameter 5 9 ≤ 27 :=
  diameter_le_of_cover cover_6_mod_9 products_6_mod_9

/-- The even part of the tail starting at 32 lies in eight orbits. -/
theorem cover_6_mod_10 : Covers 5 10 32 (representativeKeys 6 10) := by sorry

theorem upper_6_mod_10 : diameter 5 10 ≤ 32 :=
  diameter_le_of_zero_pair (by decide) 0 cover_6_mod_10 (by native_decide)

theorem cover_6_mod_11 : Covers 5 11 31 (representativeKeys 6 11) := by sorry

theorem upper_6_mod_11 : diameter 5 11 ≤ 30 :=
  diameter_le_of_cover cover_6_mod_11 products_6_mod_11

theorem cover_6_mod_12 : Covers 5 12 35 (representativeKeys 6 12) := by sorry

theorem upper_6_mod_12 : diameter 5 12 ≤ 34 :=
  diameter_le_of_cover cover_6_mod_12 products_6_mod_12

theorem cover_7_mod_4 : Covers 6 4 31 [] := by sorry

theorem upper_7_mod_4 : diameter 6 4 ≤ 30 :=
  diameter_le_of_empty_cover cover_7_mod_4

theorem cover_7_mod_5 : Covers 6 5 31 [] := by sorry

theorem upper_7_mod_5 : diameter 6 5 ≤ 30 :=
  diameter_le_of_empty_cover cover_7_mod_5

theorem cover_7_mod_6 : Covers 6 6 35 [] := by sorry

theorem upper_7_mod_6 : diameter 6 6 ≤ 34 :=
  diameter_le_of_empty_cover cover_7_mod_6

theorem cover_7_mod_7 : Covers 6 7 35 (representativeKeys 7 7) := by sorry

theorem upper_7_mod_7 : diameter 6 7 ≤ 34 :=
  diameter_le_of_cover cover_7_mod_7 products_7_mod_7

theorem cover_8_mod_3 : Covers 7 3 33 (representativeKeys 8 3) := by sorry

theorem upper_8_mod_3 : diameter 7 3 ≤ 32 :=
  diameter_le_of_cover cover_8_mod_3 products_8_mod_3

theorem cover_8_mod_4 : Covers 7 4 39 [] := by sorry

theorem upper_8_mod_4 : diameter 7 4 ≤ 38 :=
  diameter_le_of_empty_cover cover_8_mod_4

theorem cover_8_mod_5 : Covers 7 5 39 (representativeKeys 8 5) := by sorry

theorem upper_8_mod_5 : diameter 7 5 ≤ 38 :=
  diameter_le_of_cover cover_8_mod_5 products_8_mod_5

theorem cover_9_mod_2 : Covers 8 2 44 [] := by sorry

theorem upper_9_mod_2 : diameter 8 2 ≤ 43 :=
  diameter_le_of_empty_cover cover_9_mod_2

theorem cover_9_mod_3 : Covers 8 3 41 (representativeKeys 9 3) := by sorry

theorem upper_9_mod_3 : diameter 8 3 ≤ 40 :=
  diameter_le_of_cover cover_9_mod_3 products_9_mod_3

theorem cover_10_mod_2 : Covers 9 2 54 (representativeKeys 10 2) := by sorry

theorem upper_10_mod_2 : diameter 9 2 ≤ 53 :=
  diameter_le_of_cover cover_10_mod_2 products_10_mod_2

theorem cover_11_mod_2 : Covers 10 2 65 (representativeKeys 11 2) := by sorry

theorem upper_11_mod_2 : diameter 10 2 ≤ 64 :=
  diameter_le_of_cover cover_11_mod_2 products_11_mod_2

end UnitriangularModularDiameter.Exact
