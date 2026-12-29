module

public import BinaryShifts
public import ExactDiameters.Binary.WindowBits
public import ExactDiameters.Binary.Tower.TowerBits
import Std.Tactic.BVDecide

/-! # Column products and tests on packed bits -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

local macro "literal_shifts" : tactic =>
  `(tactic| simp only [show UInt64.ofNat 0 = 0 from rfl,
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
    show UInt64.ofNat 63 = 63 from rfl])

set_option linter.unusedSimpArgs false

theorem turn_bits11 (b g : Wide) :
    ∀ i ∈ [0,1,2,3,4,5,6,7,8,9], bit (turn11 b g.w) i = productBit b g i 10 := by
  cases b; cases g
  simp +decide only [List.forall_mem_cons,List.not_mem_nil,productBit,full,cell,entry,
    bit,front,turn11,applyCol,columns,units,triangle]
  literal_shifts
  bv_decide

theorem turn_bits10 (b g : Key) :
    ∀ i ∈ [0,1,2,3,4,5,6,7,8], bit (turn10 b g.v) i = dot b g i 9 := by
  cases b; cases g
  simp +decide only [List.forall_mem_cons,List.not_mem_nil,dot,upper,entry,
    bit,turn10,applyCol,columns,units,triangle]
  literal_shifts
  bv_decide

theorem bit_eq11 {x y : W}
    (h : ∀ i ∈ [0,1,2,3,4,5,6,7,8,9], bit x i = bit y i) :
    x &&& 1023 = y &&& 1023 := by
  have h0 : ((x >>> 0) &&& 1 == 1) = ((y >>> 0) &&& 1 == 1) := h 0 (by decide)
  have h1 : ((x >>> 1) &&& 1 == 1) = ((y >>> 1) &&& 1 == 1) := h 1 (by decide)
  have h2 : ((x >>> 2) &&& 1 == 1) = ((y >>> 2) &&& 1 == 1) := h 2 (by decide)
  have h3 : ((x >>> 3) &&& 1 == 1) = ((y >>> 3) &&& 1 == 1) := h 3 (by decide)
  have h4 : ((x >>> 4) &&& 1 == 1) = ((y >>> 4) &&& 1 == 1) := h 4 (by decide)
  have h5 : ((x >>> 5) &&& 1 == 1) = ((y >>> 5) &&& 1 == 1) := h 5 (by decide)
  have h6 : ((x >>> 6) &&& 1 == 1) = ((y >>> 6) &&& 1 == 1) := h 6 (by decide)
  have h7 : ((x >>> 7) &&& 1 == 1) = ((y >>> 7) &&& 1 == 1) := h 7 (by decide)
  have h8 : ((x >>> 8) &&& 1 == 1) = ((y >>> 8) &&& 1 == 1) := h 8 (by decide)
  have h9 : ((x >>> 9) &&& 1 == 1) = ((y >>> 9) &&& 1 == 1) := h 9 (by decide)
  clear h
  bv_decide

theorem bit_eq10 {x y : W}
    (h : ∀ i ∈ [0,1,2,3,4,5,6,7,8], bit x i = bit y i) :
    x &&& 511 = y &&& 511 := by
  have h0 : ((x >>> 0) &&& 1 == 1) = ((y >>> 0) &&& 1 == 1) := h 0 (by decide)
  have h1 : ((x >>> 1) &&& 1 == 1) = ((y >>> 1) &&& 1 == 1) := h 1 (by decide)
  have h2 : ((x >>> 2) &&& 1 == 1) = ((y >>> 2) &&& 1 == 1) := h 2 (by decide)
  have h3 : ((x >>> 3) &&& 1 == 1) = ((y >>> 3) &&& 1 == 1) := h 3 (by decide)
  have h4 : ((x >>> 4) &&& 1 == 1) = ((y >>> 4) &&& 1 == 1) := h 4 (by decide)
  have h5 : ((x >>> 5) &&& 1 == 1) = ((y >>> 5) &&& 1 == 1) := h 5 (by decide)
  have h6 : ((x >>> 6) &&& 1 == 1) = ((y >>> 6) &&& 1 == 1) := h 6 (by decide)
  have h7 : ((x >>> 7) &&& 1 == 1) = ((y >>> 7) &&& 1 == 1) := h 7 (by decide)
  have h8 : ((x >>> 8) &&& 1 == 1) = ((y >>> 8) &&& 1 == 1) := h 8 (by decide)
  clear h
  bv_decide

theorem mask11 (x v w y : W) :
    turn11 ⟨x,v,w⟩ y &&& 1023 = turn11 ⟨x,v,w⟩ y := by
  unfold turn11; bv_decide

theorem mask10 (x v y : W) : turn10 ⟨x,v⟩ y &&& 511 = turn10 ⟨x,v⟩ y := by
  unfold turn10; bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
