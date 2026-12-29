module

public import ExactDiameters.Insertion.InsertionCover
public import ExactDiameters.GapVerify20

/-! # Exact diameter in size five modulo 20 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

namespace Insertion

theorem cover_mod_20 : Covers 20 words20 := by
  exact covers_of_remaining shortMiddle20
    (GapSearch.remaining_of_check (by decide) (by decide) shortMiddle20
      runPairings20 GapSearch.check20)

end Insertion

theorem diameter_5_mod_20 : diameter 4 20 = 40 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_20

end UnitriangularModularDiameter.Exact
