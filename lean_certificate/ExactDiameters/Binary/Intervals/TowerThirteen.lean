module

public import ExactDiameters.Binary.Intervals.IntervalBounds
public import ExactDiameters.TowerThirteenLifts
public import ExactDiameters.TowerThirteenMiddle

/-! # Both lifts at total cost 13 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

theorem checkedThirteen :
    Stream.advance (BinaryBall.generate 34) keys11 (suite 9 13 5 6 3 1) 13 13 2 2 3 [9,10,11,12] = true :=
  Intervals.advance
    (Intervals.all28_1 checkedThirteenLifts)
    (Intervals.all28_1 checkedThirteenMiddle)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
