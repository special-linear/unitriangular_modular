module

public import SixBatches
meta import SixBatches

/-! # Lifts of column cost 8,9,13,12 in size six modulo nine -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

theorem nineEdge : check 8 20 28 13 3
    [91615290664612,91615292024927,92368419915856,99233915938952] [8,9,13,12] = true := by native_decide

end UnitriangularModularDiameter.Exact.FoldedSix
