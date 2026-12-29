module

public import ExactDiameters.Insertion.InsertionCover
public import ExactDiameters.GapVerify18

/-! # Exact diameter in size five modulo 18 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

namespace Insertion

theorem cover_mod_18 : Covers 18 words18 := by
  exact covers_of_remaining shortMiddle18
    (GapSearch.remaining_of_check (by decide) (by decide) shortMiddle18
      runPairings18 GapSearch.check18)

end Insertion

theorem diameter_5_mod_18 : diameter 4 18 = 36 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_18

end UnitriangularModularDiameter.Exact
