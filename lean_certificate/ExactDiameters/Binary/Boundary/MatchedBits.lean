module

public import BinaryMatch
import Std.Tactic.BVDecide

/-! # Recovering the inverse corner and the parity from the boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Matched
set_option maxHeartbeats 1500000

theorem top (b g : Wide) (he : turn11 b g.w = 0) :
    b.w &&& 1 = g.w &&& 1 ^^^ correction (wall11 g) (wall11 (mirror11 b)) := by
  cases b
  cases g
  simp only [turn11,applyCol,columns,units,triangle] at he
  simp only [correction,reverseNine,wall11,mirror11,front,mirror,flip,swap]
  bv_decide

theorem read (g : Wide) : code (wall11 g) (g.w &&& 1) = last g := by
  apply congrArg UInt64.toNat
  unfold wall11
  bv_decide

theorem odd (g : Wide) :
    (shade (embed (inner11 g)) ^^ bit (wall11 g) 8 ^^ bit (wall11 (mirror11 g)) 8) =
      parity11 g := by
  cases g
  simp only [parity11,shade,embed,bit,Nat.toUInt64,inner11,wall11,mirror11,front,mirror,flip,swap]
  simp only [show UInt64.ofNat 0 = 0 from rfl,
    show UInt64.ofNat 8 = 8 from rfl,
    show UInt64.ofNat 9 = 9 from rfl,
    show UInt64.ofNat 18 = 18 from rfl,
    show UInt64.ofNat 27 = 27 from rfl,
    show UInt64.ofNat 36 = 36 from rfl,
    show UInt64.ofNat 45 = 45 from rfl,
    show UInt64.ofNat 54 = 54 from rfl,
    show UInt64.ofNat 63 = 63 from rfl]
  bv_decide

theorem choose {z : W} (hz : z < 2) {m n v r : W}
    (h₁ : hasBit m (slot r z) = true) (h₂ : hasBit n (slot v z) = true) :
    (((m >>> (r &&& (7 : W))) &&& (n >>> (v &&& (7 : W)))) &&& (257 : W)) &&&
      ((1 : W) <<< (z <<< (3 : W))) ≠ 0 := by
  unfold hasBit slot at h₁ h₂
  bv_decide

end Matched

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
