module

public import ExactDiameters.PrimeSeven
meta import PrimeFlagSearch
meta import ExactDiameters.PrimeSeven

/-! # The antidiagonal of size seven modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PrimeFlag

def rows7mod7 : Basis 7 6 :=
  #v[#v[1, 0, 0, 0, 0, 0, 0],
     #v[0, 1, 0, 0, 0, 0, 0],
     #v[0, 0, 1, 0, 0, 0, 0],
     #v[0, 0, 0, 1, 0, 0, 0],
     #v[0, 0, 2, 0, 1, 0, 0],
     #v[0, 2, 0, 0, 0, 1, 0],
     #v[2, 0, 0, 0, 0, 0, 1]]

def pivots7mod7 : BinaryFlag.Pivots 7 := #v[6, 5, 4, 3, 2, 1, 0]
def coeff7mod7 : Coeff 7 6 := #v[3, 3, 3, 1, 2, 2, 2]

theorem check7mod7 : check (List.finRange 6) inv7 33 21 0 6 false
    (List.finRange 3) rows7mod7 pivots7mod7 coeff7mod7 = true := by native_decide

end UnitriangularModularDiameter.Exact.PrimeFlag
