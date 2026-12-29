module

public import ExactDiameters.Insertion.InsertionCover
public import ExactDiameters.GapVerify17

/-! # Exact diameter in size five modulo 17 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

namespace Insertion

theorem cover_mod_17 : Covers 17 words17 := by
  exact covers_of_remaining shortMiddle17
    (GapSearch.remaining_of_check (by decide) (by decide) shortMiddle17
      runPairings17 GapSearch.check17)

end Insertion

theorem diameter_5_mod_17 : diameter 4 17 = 32 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_17

end UnitriangularModularDiameter.Exact
