module

public import ExactDiameters.Binary.Intervals.IntervalBounds
public import ExactDiameters.TowerTwelveLifts
public import ExactDiameters.TowerTwelveMiddle

/-! # Both lifts at total cost 12 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

theorem checkedTwelve :
    Stream.advance (BinaryBall.generate 34) keys11 (suite 10 12 5 6 3 1) 12 13 1 1 3 [10,11,12] = true :=
  Intervals.advance
    (Intervals.all28_1 checkedTwelveLifts)
    (Intervals.all28_1 checkedTwelveMiddle)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
