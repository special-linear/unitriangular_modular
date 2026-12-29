module

public import ExactDiameters.Binary.Intervals.QueueBounds
public import ExactDiameters.TowerFinalLast0
public import ExactDiameters.TowerFinalLast1
public import ExactDiameters.TowerFinalLast2
public import ExactDiameters.TowerFinalLast3
public import ExactDiameters.TowerFinalLast4
public import ExactDiameters.TowerFinalLast5
public import ExactDiameters.TowerFinalLast6
public import ExactDiameters.TowerFinalLast7

/-! # Boundary tests above total cost 14 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

theorem checkedFinal :
    Stream.outer (BinaryBall.generate 34) keys11 (suite 7 15 0 6 0 1) 15 3 = true :=
  Intervals.outer
    (Intervals.all36_8
      (Intervals.last_group checkedFinalLast0)
      (Intervals.last_group checkedFinalLast1)
      (Intervals.last_group checkedFinalLast2)
      (Intervals.last_group checkedFinalLast3)
      (Intervals.last_group checkedFinalLast4)
      (Intervals.last_group checkedFinalLast5)
      (Intervals.last_group checkedFinalLast6)
      (Intervals.last_group checkedFinalLast7))

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
