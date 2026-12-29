module

public import PairColumns
meta import PairColumns

/-! # Two-column exclusion in size six modulo 8 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PairColumns

def witness8 : Mat 7 :=
  #v[#v[1, 4, 3, 0, 0, 3],
     #v[0, 1, 0, 0, 0, 4],
     #v[0, 0, 1, 0, 0, 0],
     #v[0, 0, 0, 1, 4, 1],
     #v[0, 0, 0, 0, 1, 4],
     #v[0, 0, 0, 0, 0, 1]]

def inverse8 : Mat 7 :=
  #v[#v[1, 4, 5, 0, 0, 5],
     #v[0, 1, 0, 0, 0, 4],
     #v[0, 0, 1, 0, 0, 0],
     #v[0, 0, 0, 1, 4, 7],
     #v[0, 0, 0, 0, 1, 4],
     #v[0, 0, 0, 0, 0, 1]]

theorem check8 : certificate mod8 witness8 inverse8 26 26 = true := by native_decide

end UnitriangularModularDiameter.Exact.PairColumns
