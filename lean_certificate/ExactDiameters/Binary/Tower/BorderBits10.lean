module

public import BinaryBorder
import Std.Tactic.BVDecide

/-! # Projection identities for the binary borders in size 10 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem inner10_mask (g : Key) :
    inner10 g &&& interiorMask false = inner10 g := by
  cases g
  simp only [inner10,interiorMask,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem inner10_dense (g : Key) :
    unpack (gather (inner10 g) ||| ((inner10 g >>> 56) <<< 28)) = inner10 g ∧
    gather (inner10 g) ||| ((inner10 g >>> 56) <<< 28) < 268435456 := by
  cases g
  simp only [inner10,gather,unpack,spread]
  bv_decide

theorem inner10_reflect (g : Key) :
    inner10 (mirror g) = reflectInner false (inner10 g) := by
  cases g
  simp only [inner10,mirror,flip,swap,reflectInner,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem inner10_inv (g : Key) :
    inner10 (inverse g) = inverse9 (inner10 g) := by
  cases g
  simp only [inner10,inverse,inverse9,triangle,extendInv,applyCol,columns,units]
  bv_decide

theorem wall10_inv (g : Key) :
    wall10 (inverse g) = applyCol (inverse9 (inner10 g)) (wall10 g) := by
  cases g
  simp only [wall10,inner10,inverse,inverse9,triangle,extendInv,applyCol,columns,units]
  bv_decide

theorem wall10_reflect_inv (g : Key) :
    wall10 (mirror (inverse g)) =
      applyCol (reflectInner false (inverse9 (inner10 g))) (wall10 (mirror g)) := by
  cases g
  simp only [wall10,inner10,mirror,flip,swap,reflectInner,↓reduceIte,
    inverse,inverse9,triangle,extendInv,applyCol,columns,units]
  bv_decide

theorem wall10_flip (g : Key) :
    wall10 (mirror (mirror g)) = wall10 g ∧
    (mirror g).v &&& 1 = g.v &&& 1 := by
  cases g
  simp only [wall10,mirror,flip,swap]
  bv_decide

theorem frame10_bits (g : Key) :
    frame10 (inner10 g) (wall10 g) (wall10 (mirror g)) (g.v &&& 1) =
      ⟨g.x &&& triangle,g.v &&& 511⟩ := by
  cases g
  simp only [Key.mk.injEq,frame10,wall10,inner10,mirror,flip,swap,triangle]
  bv_decide

theorem tail10_formula (g : Key) (i : W) :
    turned false (inner10 g) (wall10 g) (wall10 (mirror g)) (g.v &&& 1) i =
      turn10 g (offset false i) := by
  cases g
  simp only [turned,tail1,tail2,tail3,addTail,mixBit,offset,wall10,inner10,
    mirror,flip,swap,turn10,applyCol,columns,units,triangle,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem offset10_lt (i : W) : offset false i < 512 := by
  simp only [offset,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem wall10_lt (g : Key) : wall10 g < 256 := by
  cases g; unfold wall10; bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
