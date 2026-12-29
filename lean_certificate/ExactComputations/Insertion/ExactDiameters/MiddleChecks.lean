module

public import ExactDiameters.MiddleWords
meta import ExactDiameters.MiddleWords

/-! # A middle word of length at most twice the half-modulus for every ordered triple -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

theorem shortMiddle17 : ShortMiddle 17 words17 :=
  middleCheck_sound (k := 16) (by native_decide)

theorem shortMiddle18 : ShortMiddle 18 words18 :=
  middleCheck_sound (k := 17) (by native_decide)

theorem shortMiddle19 : ShortMiddle 19 words19 :=
  middleCheck_sound (k := 18) (by native_decide)

theorem shortMiddle20 : ShortMiddle 20 words20 :=
  middleCheck_sound (k := 19) (by native_decide)

end UnitriangularModularDiameter.Exact.Insertion
