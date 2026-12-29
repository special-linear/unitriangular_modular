module

public import SixSieve
meta import SixSieve

/-! # Lifts of column cost 11 in size six modulo nine -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

theorem nineEleven : Sieve.check 8 20 28 13 3 246598
    [91615290664612,91615292024927,92368419915856,99233915938952] [11] = true := by native_decide

end UnitriangularModularDiameter.Exact.FoldedSix
