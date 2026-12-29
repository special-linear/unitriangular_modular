module

public import ExactDiameters.RunPairing
meta import ExactDiameters.RunPairing
meta import ExactDiameters.MiddleWords

/-! # Corner pairings on the four middle-word lists -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

theorem runPairings17 : RunPairings 17 words17 :=
  runPairings_of_check (by native_decide)

theorem runPairings18 : RunPairings 18 words18 :=
  runPairings_of_check (by native_decide)

theorem runPairings19 : RunPairings 19 words19 :=
  runPairings_of_check (by native_decide)

theorem runPairings20 : RunPairings 20 words20 :=
  runPairings_of_check (by native_decide)

end UnitriangularModularDiameter.Exact.Insertion
