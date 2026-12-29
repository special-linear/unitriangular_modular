module

public import FoldedSix
meta import FoldedSix

/-! # The size-five length labels modulo nine -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

theorem labels9 : valid 8 (chart 8) (generate 8 (chart 8) 20) 20 = true := by
  native_decide

end UnitriangularModularDiameter.Exact.FoldedSix
