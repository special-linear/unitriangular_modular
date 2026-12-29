module

public import FoldedSix
meta import FoldedSix

/-! # The size-five length labels modulo ten -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

theorem labels10 : valid 9 (chart 9) (generate 9 (chart 9) 24) 24 = true := by
  native_decide

end UnitriangularModularDiameter.Exact.FoldedSix
