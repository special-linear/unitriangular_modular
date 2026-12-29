module

public import SevenBall
meta import SevenBall

/-! # Exhaustion of column lifts in size six modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.SevenBall

def keys : List Nat := [849929990,849946797,849954000,864727353,864760967,864777774]

theorem checked : certificate keys 19 = true := by native_decide

end UnitriangularModularDiameter.Exact.SevenBall
