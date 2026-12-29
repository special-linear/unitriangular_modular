module

public import BinaryFlagSearch
meta import BinaryFlagSearch

/-! # Exhaustion of the binary pivot searches -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BinaryFlag

def rows9 : Rows 9 := #v[1, 2, 4, 8, 17, 36, 68, 130, 265]
def pivots9 : Pivots 9 := #v[8, 7, 6, 3, 4, 5, 2, 1, 0]

theorem check9 : check (List.finRange 8) 41 33 0 rows9 pivots9 = true := by
  native_decide

def rows10 : Rows 10 := #v[1, 3, 4, 8, 16, 56, 65, 132, 307, 529]
def pivots10 : Pivots 10 := #v[9, 8, 7, 5, 4, 3, 6, 2, 1, 0]

theorem check10 : check (List.finRange 9) 51 42 0 rows10 pivots10 = true := by
  native_decide

def rows11 : Rows 11 := #v[1, 2, 4, 8, 16, 32, 66, 136, 260, 530, 1073]
def pivots11 : Pivots 11 := #v[10, 9, 8, 7, 4, 5, 6, 3, 2, 1, 0]

theorem check11 : check (List.finRange 10) 62 52 0 rows11 pivots11 = true := by
  native_decide

end UnitriangularModularDiameter.Exact.BinaryFlag
