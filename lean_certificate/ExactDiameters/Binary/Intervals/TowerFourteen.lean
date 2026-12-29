module

public import ExactDiameters.Binary.Intervals.IntervalBounds
public import ExactDiameters.TowerFourteenLifts0
public import ExactDiameters.TowerFourteenLifts1
public import ExactDiameters.TowerFourteenMiddle0
public import ExactDiameters.TowerFourteenMiddle1
public import ExactDiameters.TowerFourteenMiddle2
public import ExactDiameters.TowerFourteenMiddle3

/-! # Both lifts at total cost 14 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

theorem checkedFourteen :
    Stream.advance (BinaryBall.generate 34) keys11 (suite 8 14 5 6 3 1) 14 12 2 2 3 [8,9,10,11] = true :=
  Intervals.advance
    (Intervals.all28_2 checkedFourteenLifts0 checkedFourteenLifts1)
    (Slices.of_points (Slices.spec (Intervals.all28_4
      checkedFourteenMiddle0 checkedFourteenMiddle1
      checkedFourteenMiddle2 checkedFourteenMiddle3)))

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
