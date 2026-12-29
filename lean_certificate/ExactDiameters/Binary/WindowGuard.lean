module

public import ExactDiameters.Binary.WindowBits
public import BinaryStrips
import Std.Tactic.BVDecide

/-! # Equality and length parity in packed binary coordinates -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem sameBits {b g : Key} (h : same b g = true) :
    Above (fun i j => entry b i j = entry g i j) := by
  cases b
  cases g
  simp only [same, Bool.and_eq_true, beq_iff_eq, triangle] at h
  simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,
    entry,embed,bit]
  simp only [show UInt64.ofNat 0 = 0 from rfl,
    show UInt64.ofNat 1 = 1 from rfl,
    show UInt64.ofNat 2 = 2 from rfl,
    show UInt64.ofNat 3 = 3 from rfl,
    show UInt64.ofNat 4 = 4 from rfl,
    show UInt64.ofNat 5 = 5 from rfl,
    show UInt64.ofNat 6 = 6 from rfl,
    show UInt64.ofNat 7 = 7 from rfl,
    show UInt64.ofNat 8 = 8 from rfl,
    show UInt64.ofNat 9 = 9 from rfl,
    show UInt64.ofNat 10 = 10 from rfl,
    show UInt64.ofNat 11 = 11 from rfl,
    show UInt64.ofNat 12 = 12 from rfl,
    show UInt64.ofNat 13 = 13 from rfl,
    show UInt64.ofNat 14 = 14 from rfl,
    show UInt64.ofNat 15 = 15 from rfl,
    show UInt64.ofNat 16 = 16 from rfl,
    show UInt64.ofNat 17 = 17 from rfl,
    show UInt64.ofNat 18 = 18 from rfl,
    show UInt64.ofNat 19 = 19 from rfl,
    show UInt64.ofNat 20 = 20 from rfl,
    show UInt64.ofNat 21 = 21 from rfl,
    show UInt64.ofNat 22 = 22 from rfl,
    show UInt64.ofNat 23 = 23 from rfl,
    show UInt64.ofNat 24 = 24 from rfl,
    show UInt64.ofNat 25 = 25 from rfl,
    show UInt64.ofNat 26 = 26 from rfl,
    show UInt64.ofNat 27 = 27 from rfl,
    show UInt64.ofNat 28 = 28 from rfl,
    show UInt64.ofNat 29 = 29 from rfl,
    show UInt64.ofNat 30 = 30 from rfl,
    show UInt64.ofNat 31 = 31 from rfl,
    show UInt64.ofNat 32 = 32 from rfl,
    show UInt64.ofNat 33 = 33 from rfl,
    show UInt64.ofNat 34 = 34 from rfl,
    show UInt64.ofNat 35 = 35 from rfl,
    show UInt64.ofNat 36 = 36 from rfl,
    show UInt64.ofNat 37 = 37 from rfl,
    show UInt64.ofNat 38 = 38 from rfl,
    show UInt64.ofNat 39 = 39 from rfl,
    show UInt64.ofNat 40 = 40 from rfl,
    show UInt64.ofNat 41 = 41 from rfl,
    show UInt64.ofNat 42 = 42 from rfl,
    show UInt64.ofNat 43 = 43 from rfl,
    show UInt64.ofNat 44 = 44 from rfl,
    show UInt64.ofNat 45 = 45 from rfl,
    show UInt64.ofNat 46 = 46 from rfl,
    show UInt64.ofNat 47 = 47 from rfl,
    show UInt64.ofNat 48 = 48 from rfl,
    show UInt64.ofNat 49 = 49 from rfl,
    show UInt64.ofNat 50 = 50 from rfl,
    show UInt64.ofNat 51 = 51 from rfl,
    show UInt64.ofNat 52 = 52 from rfl,
    show UInt64.ofNat 53 = 53 from rfl,
    show UInt64.ofNat 54 = 54 from rfl,
    show UInt64.ofNat 55 = 55 from rfl,
    show UInt64.ofNat 56 = 56 from rfl,
    show UInt64.ofNat 57 = 57 from rfl,
    show UInt64.ofNat 58 = 58 from rfl,
    show UInt64.ofNat 59 = 59 from rfl,
    show UInt64.ofNat 60 = 60 from rfl,
    show UInt64.ofNat 61 = 61 from rfl,
    show UInt64.ofNat 62 = 62 from rfl,
    show UInt64.ofNat 63 = 63 from rfl]
  bv_decide

theorem lastBits (x y : W) (h : ∀ i : Fin 8,
    entry (embed x) i.val 8 = entry (embed y) i.val 8) :
    col9 x = col9 y := by
  have he : bit x 56 = bit y 56 ∧
      bit x 57 = bit y 57 ∧
      bit x 58 = bit y 58 ∧
      bit x 59 = bit y 59 ∧
      bit x 60 = bit y 60 ∧
      bit x 61 = bit y 61 ∧
      bit x 62 = bit y 62 ∧
      bit x 63 = bit y 63 :=
    ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7⟩
  apply congrArg UInt64.toNat
  simp only [bit,Nat.toUInt64,    show UInt64.ofNat 56 = 56 from rfl,
    show UInt64.ofNat 57 = 57 from rfl,
    show UInt64.ofNat 58 = 58 from rfl,
    show UInt64.ofNat 59 = 59 from rfl,
    show UInt64.ofNat 60 = 60 from rfl,
    show UInt64.ofNat 61 = 61 from rfl,
    show UInt64.ofNat 62 = 62 from rfl,
    show UInt64.ofNat 63 = 63 from rfl] at he
  bv_decide

theorem stepShade (b : Key) (c : Fin 9) : shade (move b c) = !shade b := by
  have hc : ∀ i : Fin 9, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by decide
  specialize hc c
  cases b
  unfold move
  generalize c.val = n at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [shade,bit,move9,moveCol,units,triangle,Nat.toUInt64] <;>
    simp only [show UInt64.ofNat 0 = 0 from rfl,
    show UInt64.ofNat 1 = 1 from rfl,
    show UInt64.ofNat 2 = 2 from rfl,
    show UInt64.ofNat 3 = 3 from rfl,
    show UInt64.ofNat 4 = 4 from rfl,
    show UInt64.ofNat 5 = 5 from rfl,
    show UInt64.ofNat 6 = 6 from rfl,
    show UInt64.ofNat 7 = 7 from rfl,
    show UInt64.ofNat 8 = 8 from rfl,
    show UInt64.ofNat 9 = 9 from rfl,
    show UInt64.ofNat 18 = 18 from rfl,
    show UInt64.ofNat 27 = 27 from rfl,
    show UInt64.ofNat 36 = 36 from rfl,
    show UInt64.ofNat 45 = 45 from rfl,
    show UInt64.ofNat 54 = 54 from rfl,
    show UInt64.ofNat 63 = 63 from rfl] <;>
    bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep
