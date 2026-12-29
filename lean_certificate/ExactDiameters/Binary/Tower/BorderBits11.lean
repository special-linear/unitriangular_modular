module

public import BinaryBorder
import Std.Tactic.BVDecide

/-! # Projection identities for the binary borders in size 11 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem inner11_mask (g : Wide) :
    inner11 g &&& interiorMask true = inner11 g := by
  cases g
  simp only [inner11,interiorMask,triangle,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem inner11_dense (g : Wide) :
    unpack (gather (inner11 g) ||| ((inner11 g >>> 56) <<< 28)) = inner11 g ∧
    gather (inner11 g) ||| ((inner11 g >>> 56) <<< 28) < 68719476736 := by
  cases g
  simp only [inner11,gather,unpack,spread]
  bv_decide

theorem inner11_reflect (g : Wide) :
    inner11 (mirror11 g) = reflectInner true (inner11 g) := by
  cases g
  simp only [inner11,mirror11,front,mirror,flip,swap,reflectInner,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem inner11_inv (g : Wide) :
    inner11 (inverse11 g) = inverse9 (inner11 g) := by
  cases g
  simp only [inner11,inverse11,above,front,inverse,inverse9,triangle,extendInv,applyCol,columns,units]
  bv_decide

theorem wall11_inv (g : Wide) :
    wall11 (inverse11 g) = applyCol (inverse9 (inner11 g)) (wall11 g) := by
  cases g
  simp only [wall11,inner11,inverse11,above,front,inverse,inverse9,triangle,extendInv,applyCol,columns,units]
  bv_decide

theorem sides11_agree (g b : Wide)
    (h : ∀ i j : Fin 11, i < j → cell g i.val j.val = cell b i.val j.val) :
    inner11 g = inner11 b ∧ wall11 g = wall11 b := by
  have e2_1 : (g.x >>> 9 &&& 1 == 1) = (b.x >>> 9 &&& 1 == 1) := h 1 2 (by decide)
  have e3_1 : (g.x >>> 17 &&& 1 == 1) = (b.x >>> 17 &&& 1 == 1) := h 1 3 (by decide)
  have e3_2 : (g.x >>> 18 &&& 1 == 1) = (b.x >>> 18 &&& 1 == 1) := h 2 3 (by decide)
  have e4_1 : (g.x >>> 25 &&& 1 == 1) = (b.x >>> 25 &&& 1 == 1) := h 1 4 (by decide)
  have e4_2 : (g.x >>> 26 &&& 1 == 1) = (b.x >>> 26 &&& 1 == 1) := h 2 4 (by decide)
  have e4_3 : (g.x >>> 27 &&& 1 == 1) = (b.x >>> 27 &&& 1 == 1) := h 3 4 (by decide)
  have e5_1 : (g.x >>> 33 &&& 1 == 1) = (b.x >>> 33 &&& 1 == 1) := h 1 5 (by decide)
  have e5_2 : (g.x >>> 34 &&& 1 == 1) = (b.x >>> 34 &&& 1 == 1) := h 2 5 (by decide)
  have e5_3 : (g.x >>> 35 &&& 1 == 1) = (b.x >>> 35 &&& 1 == 1) := h 3 5 (by decide)
  have e5_4 : (g.x >>> 36 &&& 1 == 1) = (b.x >>> 36 &&& 1 == 1) := h 4 5 (by decide)
  have e6_1 : (g.x >>> 41 &&& 1 == 1) = (b.x >>> 41 &&& 1 == 1) := h 1 6 (by decide)
  have e6_2 : (g.x >>> 42 &&& 1 == 1) = (b.x >>> 42 &&& 1 == 1) := h 2 6 (by decide)
  have e6_3 : (g.x >>> 43 &&& 1 == 1) = (b.x >>> 43 &&& 1 == 1) := h 3 6 (by decide)
  have e6_4 : (g.x >>> 44 &&& 1 == 1) = (b.x >>> 44 &&& 1 == 1) := h 4 6 (by decide)
  have e6_5 : (g.x >>> 45 &&& 1 == 1) = (b.x >>> 45 &&& 1 == 1) := h 5 6 (by decide)
  have e7_1 : (g.x >>> 49 &&& 1 == 1) = (b.x >>> 49 &&& 1 == 1) := h 1 7 (by decide)
  have e7_2 : (g.x >>> 50 &&& 1 == 1) = (b.x >>> 50 &&& 1 == 1) := h 2 7 (by decide)
  have e7_3 : (g.x >>> 51 &&& 1 == 1) = (b.x >>> 51 &&& 1 == 1) := h 3 7 (by decide)
  have e7_4 : (g.x >>> 52 &&& 1 == 1) = (b.x >>> 52 &&& 1 == 1) := h 4 7 (by decide)
  have e7_5 : (g.x >>> 53 &&& 1 == 1) = (b.x >>> 53 &&& 1 == 1) := h 5 7 (by decide)
  have e7_6 : (g.x >>> 54 &&& 1 == 1) = (b.x >>> 54 &&& 1 == 1) := h 6 7 (by decide)
  have e8_1 : (g.x >>> 57 &&& 1 == 1) = (b.x >>> 57 &&& 1 == 1) := h 1 8 (by decide)
  have e8_2 : (g.x >>> 58 &&& 1 == 1) = (b.x >>> 58 &&& 1 == 1) := h 2 8 (by decide)
  have e8_3 : (g.x >>> 59 &&& 1 == 1) = (b.x >>> 59 &&& 1 == 1) := h 3 8 (by decide)
  have e8_4 : (g.x >>> 60 &&& 1 == 1) = (b.x >>> 60 &&& 1 == 1) := h 4 8 (by decide)
  have e8_5 : (g.x >>> 61 &&& 1 == 1) = (b.x >>> 61 &&& 1 == 1) := h 5 8 (by decide)
  have e8_6 : (g.x >>> 62 &&& 1 == 1) = (b.x >>> 62 &&& 1 == 1) := h 6 8 (by decide)
  have e8_7 : (g.x >>> 63 &&& 1 == 1) = (b.x >>> 63 &&& 1 == 1) := h 7 8 (by decide)
  have e9_1 : (g.v >>> 1 &&& 1 == 1) = (b.v >>> 1 &&& 1 == 1) := h 1 9 (by decide)
  have e9_2 : (g.v >>> 2 &&& 1 == 1) = (b.v >>> 2 &&& 1 == 1) := h 2 9 (by decide)
  have e9_3 : (g.v >>> 3 &&& 1 == 1) = (b.v >>> 3 &&& 1 == 1) := h 3 9 (by decide)
  have e9_4 : (g.v >>> 4 &&& 1 == 1) = (b.v >>> 4 &&& 1 == 1) := h 4 9 (by decide)
  have e9_5 : (g.v >>> 5 &&& 1 == 1) = (b.v >>> 5 &&& 1 == 1) := h 5 9 (by decide)
  have e9_6 : (g.v >>> 6 &&& 1 == 1) = (b.v >>> 6 &&& 1 == 1) := h 6 9 (by decide)
  have e9_7 : (g.v >>> 7 &&& 1 == 1) = (b.v >>> 7 &&& 1 == 1) := h 7 9 (by decide)
  have e9_8 : (g.v >>> 8 &&& 1 == 1) = (b.v >>> 8 &&& 1 == 1) := h 8 9 (by decide)
  have e10_1 : (g.w >>> 1 &&& 1 == 1) = (b.w >>> 1 &&& 1 == 1) := h 1 10 (by decide)
  have e10_2 : (g.w >>> 2 &&& 1 == 1) = (b.w >>> 2 &&& 1 == 1) := h 2 10 (by decide)
  have e10_3 : (g.w >>> 3 &&& 1 == 1) = (b.w >>> 3 &&& 1 == 1) := h 3 10 (by decide)
  have e10_4 : (g.w >>> 4 &&& 1 == 1) = (b.w >>> 4 &&& 1 == 1) := h 4 10 (by decide)
  have e10_5 : (g.w >>> 5 &&& 1 == 1) = (b.w >>> 5 &&& 1 == 1) := h 5 10 (by decide)
  have e10_6 : (g.w >>> 6 &&& 1 == 1) = (b.w >>> 6 &&& 1 == 1) := h 6 10 (by decide)
  have e10_7 : (g.w >>> 7 &&& 1 == 1) = (b.w >>> 7 &&& 1 == 1) := h 7 10 (by decide)
  have e10_8 : (g.w >>> 8 &&& 1 == 1) = (b.w >>> 8 &&& 1 == 1) := h 8 10 (by decide)
  have e10_9 : (g.w >>> 9 &&& 1 == 1) = (b.w >>> 9 &&& 1 == 1) := h 9 10 (by decide)
  clear h
  cases g; cases b
  simp only [inner11,wall11] at *
  bv_decide

theorem wall11_flip (g : Wide) :
    wall11 (mirror11 (mirror11 g)) = wall11 g ∧
    (mirror11 g).w &&& 1 = g.w &&& 1 := by
  cases g
  simp only [wall11,mirror11,front,mirror,flip,swap]
  bv_decide

theorem frame11_bits (g : Wide) :
    frame11 (inner11 g) (wall11 g) (wall11 (mirror11 g)) (g.w &&& 1) =
      ⟨g.x &&& triangle,g.v &&& 511,g.w &&& 1023⟩ := by
  cases g
  simp only [Wide.mk.injEq,frame11,wall11,inner11,mirror11,front,mirror,flip,swap,triangle]
  bv_decide

theorem tail11_formula (g : Wide) (i : W) :
    turned true (inner11 g) (wall11 g) (wall11 (mirror11 g)) (g.w &&& 1) i =
      turn11 g (offset true i) := by
  cases g
  simp only [turned,tail1,tail2,tail3,addTail,mixBit,offset,wall11,inner11,
    mirror11,front,mirror,flip,swap,turn11,applyCol,columns,units,triangle,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem offset11_lt (i : W) : offset true i < 1024 := by
  simp only [offset,Bool.false_eq_true,↓reduceIte]
  bv_decide

theorem wall11_lt (g : Wide) : wall11 g < 512 := by
  cases g; unfold wall11; bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
