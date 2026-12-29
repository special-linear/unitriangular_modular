module

public import ModEightBall
meta import ModEightBall

/-! # Exhaustion of column lifts at distance 29 in size six modulo eight -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ModEightBall

def keys : List Nat :=
  [13472247056388,17629842540548,17870293600260,17870294616164,17870294648836,17902506903556]

theorem checked : certificate keys 20 = true := by native_decide

end UnitriangularModularDiameter.Exact.ModEightBall
