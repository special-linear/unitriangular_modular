module

public import ExactDiameters.Insertion.InsertionCover
public import ExactDiameters.GapVerify19

/-! # Exact diameter in size five modulo 19 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

namespace Insertion

theorem cover_mod_19 : Covers 19 words19 := by
  exact covers_of_remaining shortMiddle19
    (GapSearch.remaining_of_check (by decide) (by decide) shortMiddle19
      runPairings19 GapSearch.check19)

end Insertion

theorem diameter_5_mod_19 : diameter 4 19 = 36 :=
  Insertion.exact_of_cover (by decide) Insertion.cover_mod_19

end UnitriangularModularDiameter.Exact
