module

public import FoldedSix
meta import FoldedSix

/-! # The size-five length labels modulo eleven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

theorem labels11 : valid 10 (chart 10) (generate 10 (chart 10) 23) 23 = true := by
  native_decide

end UnitriangularModularDiameter.Exact.FoldedSix
