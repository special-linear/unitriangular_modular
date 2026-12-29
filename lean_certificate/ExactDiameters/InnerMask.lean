module

public import BinaryInside
import Std.Tactic.BVDecide

/-! # The inverse corner and the parity of a size-ten residual -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace InnerMatch

open Matched (code)
set_option maxHeartbeats 1500000

theorem top (b g : Key) (he : turn10 b g.v = 0) :
    b.v &&& 1 = g.v &&& 1 ^^^ correction (wall10 g) (wall10 (mirror b)) := by
  cases b
  cases g
  simp only [turn10,applyCol,columns,units,triangle] at he
  simp only [correction,Matched.correction,Matched.reverseNine,wall10,mirror,flip,swap]
  bv_decide

theorem read (g : Key) : code (wall10 g) (g.v &&& 1) = col10 g := by
  apply congrArg UInt64.toNat
  unfold wall10
  bv_decide

theorem odd (g : Key) :
    (shade (embed (inner10 g)) ^^ bit (wall10 g) 7 ^^ bit (wall10 (mirror g)) 7) =
      shade g := by
  cases g
  simp only [shade,embed,bit,Nat.toUInt64,inner10,wall10,mirror,flip,swap]
  simp only [show UInt64.ofNat 0 = 0 from rfl,
    show UInt64.ofNat 7 = 7 from rfl,
    show UInt64.ofNat 8 = 8 from rfl,
    show UInt64.ofNat 9 = 9 from rfl,
    show UInt64.ofNat 18 = 18 from rfl,
    show UInt64.ofNat 27 = 27 from rfl,
    show UInt64.ofNat 36 = 36 from rfl,
    show UInt64.ofNat 45 = 45 from rfl,
    show UInt64.ofNat 54 = 54 from rfl,
    show UInt64.ofNat 63 = 63 from rfl]
  bv_decide

end InnerMatch

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
