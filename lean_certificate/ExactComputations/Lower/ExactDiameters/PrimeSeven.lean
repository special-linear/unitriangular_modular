module

public import PrimeFlagSearch
meta import PrimeFlagSearch

/-! # The full antidiagonal of size six modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PrimeFlag

def inv7 : Table 6 := #v[0, 1, 4, 5, 2, 3, 6]

def rows6 : Basis 6 6 :=
  #v[#v[1, 0, 0, 0, 0, 0],
     #v[0, 1, 0, 0, 0, 0],
     #v[0, 0, 1, 0, 0, 0],
     #v[0, 0, 2, 1, 0, 0],
     #v[0, 2, 0, 0, 1, 0],
     #v[2, 0, 0, 0, 0, 1]]

def pivots6 : BinaryFlag.Pivots 6 := #v[5, 4, 3, 2, 1, 0]
def coeff6 : Coeff 6 6 := #v[3, 3, 3, 2, 2, 2]

theorem check6 : check (List.finRange 5) inv7 24 15 0 5 false
    [] rows6 pivots6 coeff6 = true := by native_decide

end UnitriangularModularDiameter.Exact.PrimeFlag
