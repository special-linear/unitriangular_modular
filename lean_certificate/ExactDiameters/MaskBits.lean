module

public import BinaryMasks
import Std.Tactic.BVDecide

/-! # Bit identities for the two boundary masks -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem bit_or_left (u v i : W) (h : hasBit u i = true) : hasBit (u ||| v) i = true := by
  unfold hasBit at *
  bv_decide

theorem bit_present (u i : W) : hasBit (u ||| setBit i) i = true := by
  unfold hasBit setBit
  bv_decide

theorem bit_and_both (u v i : W) (hu : hasBit u i = true) (hv : hasBit v i = true) :
    hasBit (u &&& v) i = true := by
  unfold hasBit at *
  bv_decide

theorem nonzero_bit {u i : W} (h : hasBit u i = true) : u ≠ 0 := by
  unfold hasBit at *
  bv_decide

theorem slot_lt (r z : W) (hz : z < 2) : slot r z < 16 := by
  unfold slot
  bv_decide

theorem slot_eq (r z i : W) (hz : z < 2) :
    (slot r z >>> (3 : W)) ^^^ mixBit ((slot r z &&& (7 : W)) &&& i) = z ^^^ mixBit (r &&& i) := by
  unfold slot mixBit
  bv_decide

theorem erase_lt (m : W) : eraseCorner m < 256 := by
  unfold eraseCorner
  bv_decide

theorem erase_hit (m r z : W) (hz : z < 2) (hm : hasBit m (slot r z) = true) :
    hasBit (eraseCorner m) (r &&& (7 : W)) = true := by
  unfold hasBit slot at hm
  unfold hasBit eraseCorner
  bv_decide

theorem three_lt (x : W) : x &&& (7 : W) < 8 := by bv_decide

theorem two_ids (v r : W) : ((v &&& (7 : W)) ||| ((r &&& (7 : W)) <<< (3 : W))) = (v &&& (7 : W)) + 8*(r &&& (7 : W)) := by
  bv_decide

theorem agreement (m n v r z : W) (hz : z < 2)
    (h₁ : hasBit m (slot r z) = true) (h₂ : hasBit n (slot v z) = true) :
    let a := ((m >>> (r &&& (7 : W))) &&& (n >>> (v &&& (7 : W)))) &&& (257 : W)
    a ≠ 0 ∧ (z = 0 ∨ z = 1) ∧ (z = 0 → a &&& (1 : W) ≠ 0) ∧ (z = 1 → a &&& (256 : W) ≠ 0) := by
  unfold hasBit slot at h₁ h₂
  dsimp only
  bv_decide

theorem single_bit (x : W) : x &&& (1 : W) < 2 := by bv_decide

theorem largest1 (h : W) : ((h >>> (56 : W)) <<< (7 : W) ||| ((h >>> (48 : W)) &&& (127 : W))) < 32768 := by
  bv_decide

theorem largest2 (h : W) :
    ((((h >>> (48 : W)) &&& (127 : W)) <<< (6 : W)) ||| ((h >>> (40 : W)) &&& (63 : W))) < 8192 := by
  bv_decide

theorem pivot_eq (large : Bool) (h : W) :
    pivot1 large (panelIndex large h).toUInt64 = tail1 large h ∧
    pivot2 large (panelIndex large h).toUInt64 = tail2 large h := by
  cases large <;>
    simp only [panelIndex,pivot1,pivot2,tail1,tail2,Nat.toUInt64,UInt64.ofNat_toNat,
      Bool.false_eq_true,↓reduceIte] <;> bv_decide

theorem tail_change (large : Bool) (h v : W) :
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 0 = v ∧
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 1 = v ^^^ tail1 large h ∧
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 2 = v ^^^ tail2 large h ∧
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 3 =
      v ^^^ tail1 large h ^^^ tail2 large h ∧
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 4 = v ^^^ tail3 large h ∧
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 5 =
      v ^^^ tail3 large h ^^^ tail1 large h ∧
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 6 =
      v ^^^ tail3 large h ^^^ tail2 large h ∧
    addTail v (tail1 large h) (tail2 large h) (tail3 large h) 7 =
      v ^^^ tail3 large h ^^^ tail1 large h ^^^ tail2 large h := by
  unfold addTail
  bv_decide

theorem tail_bound11 (h v i : W) (hv : v < 512) :
    addTail v (tail1 true h) (tail2 true h) (tail3 true h) i < 512 := by
  simp [addTail,tail1,tail2,tail3]
  bv_decide

theorem tail_bound10 (h v i : W) (hv : v < 256) :
    addTail v (tail1 false h) (tail2 false h) (tail3 false h) i < 256 := by
  simp [addTail,tail1,tail2,tail3]
  bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
