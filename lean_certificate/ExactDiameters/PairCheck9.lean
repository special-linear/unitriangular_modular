module

public import PairColumns
meta import PairColumns

/-! # Two-column exclusion in size six modulo 9 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PairColumns

def witness9 : Mat 8 :=
  #v[#v[1, 0, 0, 0, 0, 4],
     #v[0, 1, 0, 0, 4, 0],
     #v[0, 0, 1, 3, 0, 0],
     #v[0, 0, 0, 1, 0, 0],
     #v[0, 0, 0, 0, 1, 0],
     #v[0, 0, 0, 0, 0, 1]]

def inverse9 : Mat 8 :=
  #v[#v[1, 0, 0, 0, 0, 5],
     #v[0, 1, 0, 0, 5, 0],
     #v[0, 0, 1, 6, 0, 0],
     #v[0, 0, 0, 1, 0, 0],
     #v[0, 0, 0, 0, 1, 0],
     #v[0, 0, 0, 0, 0, 1]]

theorem check9 : certificate mod9 witness9 inverse9 26 26 = true := by native_decide

end UnitriangularModularDiameter.Exact.PairColumns
