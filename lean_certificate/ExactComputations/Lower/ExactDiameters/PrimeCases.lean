module

public import PrimeFlagSearch
meta import PrimeFlagSearch

/-! # Pivot certificates for the antidiagonal over the field of five elements -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PrimeFlag

def inv5 : Table 4 := #v[0, 1, 3, 2, 4]

def rows7 : Basis 7 4 :=
  #v[#v[1, 0, 0, 0, 0, 0, 0],
     #v[0, 1, 0, 0, 0, 0, 0],
     #v[0, 0, 1, 0, 0, 0, 0],
     #v[0, 0, 0, 1, 0, 0, 0],
     #v[0, 0, 2, 0, 1, 0, 0],
     #v[0, 2, 0, 0, 0, 1, 0],
     #v[2, 0, 0, 0, 0, 0, 1]]

def pivots7 : BinaryFlag.Pivots 7 := #v[6, 5, 4, 3, 2, 1, 0]
def coeff7 : Coeff 7 4 := #v[2, 2, 2, 1, 2, 2, 2]

theorem check7 : check (List.finRange 6) inv5 29 21 0 6 false
    (List.finRange 3) rows7 pivots7 coeff7 = true := by native_decide

def rows8 : Basis 8 4 :=
  #v[#v[1, 0, 0, 0, 0, 0, 0, 0],
     #v[0, 1, 0, 0, 0, 0, 0, 0],
     #v[0, 0, 1, 0, 0, 0, 0, 0],
     #v[0, 0, 0, 1, 0, 0, 0, 0],
     #v[0, 0, 0, 0, 1, 0, 0, 0],
     #v[0, 0, 2, 0, 0, 1, 0, 0],
     #v[0, 2, 0, 0, 0, 0, 1, 0],
     #v[2, 0, 0, 0, 0, 0, 0, 1]]

def pivots8 : BinaryFlag.Pivots 8 := #v[7, 6, 5, 3, 4, 2, 1, 0]
def coeff8 : Coeff 8 4 := #v[2, 2, 2, 1, 1, 2, 2, 2]

theorem check8 : check (List.finRange 7) inv5 37 27 0 7 false
    (List.finRange 4) rows8 pivots8 coeff8 = true := by native_decide

end UnitriangularModularDiameter.Exact.PrimeFlag
