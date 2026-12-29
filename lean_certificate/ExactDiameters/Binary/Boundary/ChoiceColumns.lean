module

public import ExactDiameters.Binary.Boundary.ChoiceBits
public import BinaryChoices
import Std.Tactic.BVDecide

/-! # Column actions only read significant digits -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Families

theorem low10 (g : Key) (x : W) :
    turn10 g (x &&& 511) = turn10 g x := by
  simp only [turn10,applyCol,columns,units]
  bv_decide

theorem fits10 (g : Key) (x : W) : (turn10 g x).toNat < 512 := by
  have he : turn10 g x < 512 := by
    unfold turn10
    bv_decide
  exact UInt64.lt_iff_toNat_lt.mp he

theorem low11 (g : Wide) (x : W) :
    turn11 g (x &&& 1023) = turn11 g x := by
  simp only [turn11,applyCol,columns,units]
  bv_decide

theorem fits11 (g : Wide) (x : W) : (turn11 g x).toNat < 1024 := by
  have he : turn11 g x < 1024 := by
    unfold turn11
    bv_decide
  exact UInt64.lt_iff_toNat_lt.mp he

end Families

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
