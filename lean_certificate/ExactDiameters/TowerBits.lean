module

public import BinaryTower
import Std.Tactic.BVDecide

/-! # Verification of the packed operations in size eleven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

def slots : List (Nat × Nat) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7),(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8),(0,9),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9),
    (0,10),(1,10),(2,10),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]

def Top (p : Nat → Nat → Prop) : Prop :=
  ∀ c ∈ slots, p c.1 c.2

theorem Top.apply {p : Nat → Nat → Prop} (hp : Top p) (i j : Fin 11) (h : i < j) :
    p i.val j.val := by
  have full : ∀ i j : Fin 11, i < j → (i.val,j.val) ∈ slots := by decide
  exact hp _ (full i j h)

/-- Expose each fixed shift count as a literal for the bit-vector tactic. -/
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

theorem mirrorBits (g : Wide) :
    Top (fun i j => cell (mirror11 g) i j = cell g (10-j) (10-i)) := by
  cases g
  simp +decide only [Top,slots,List.forall_mem_cons,List.not_mem_nil,
    mirror11,front,cell,mirror,entry,bit,flip,swap]
  literal_shifts
  bv_decide

def full (g : Wide) (i j : Nat) : Bool :=
  if i < j then cell g i j else decide (i = j)

def productBit (b g : Wide) (i j : Nat) :=
  (full b i 0 && full g 0 j) ^^
  (full b i 1 && full g 1 j) ^^
  (full b i 2 && full g 2 j) ^^
  (full b i 3 && full g 3 j) ^^
  (full b i 4 && full g 4 j) ^^
  (full b i 5 && full g 5 j) ^^
  (full b i 6 && full g 6 j) ^^
  (full b i 7 && full g 7 j) ^^
  (full b i 8 && full g 8 j) ^^
  (full b i 9 && full g 9 j) ^^
  (full b i 10 && full g 10 j)

theorem invBits (g : Wide) :
    Top (fun i j => productBit (inverse11 g) g i j = false) := by
  cases g
  simp +decide only [Top,slots,List.forall_mem_cons,List.not_mem_nil,productBit,full,
    cell,entry,bit,inverse11,front,above,inverse,inverse9,extendInv,applyCol,columns,units,triangle]
  literal_shifts
  bv_decide

private theorem colors : ∀ i : Fin 10,
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by decide

theorem stepBits (g : Wide) (c : Fin 10) :
    Top (fun i j => cell (move11 g c) i j =
      (if i == c.val then cell g i j ^^ full g (i+1) j else cell g i j)) := by
  cases g
  unfold move11
  have hc := colors c
  generalize c.val = n at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [Top,slots,List.forall_mem_cons,List.not_mem_nil,full,
      Nat.toUInt64,move9,moveCol,addRow,front,cell,entry,bit,triangle,units] <;>
    (try literal_shifts) <;> bv_decide

theorem denseBits (x : W) :
    Top (fun i j => cell (dense11 x) i j = bit x (j * (j-1) / 2 + i)) := by
  simp +decide only [Top,slots,List.forall_mem_cons,List.not_mem_nil,
    cell,entry,dense11,front,bit,spread]
  literal_shifts
  bv_decide

theorem packBits (g : Wide) :
    Top (fun i j => cell (dense11 (pack11 g)) i j = cell g i j) := by
  cases g
  simp +decide only [Top,slots,List.forall_mem_cons,List.not_mem_nil,
    cell,entry,dense11,front,bit,spread,pack11,gather]
  literal_shifts
  bv_decide

theorem last_lt (w : W) : w &&& 1023 < 1024 := by bv_decide

theorem trimBits (x v w : W) :
    Top (fun i j => cell ⟨x, v &&& 511, w &&& 1023⟩ i j = cell ⟨x,v,w⟩ i j) := by
  simp +decide only [Top,slots,List.forall_mem_cons,List.not_mem_nil,
    cell,front,entry,bit]
  literal_shifts
  bv_decide

theorem row_twice (i : Fin 10) (w : W) :
    addRow i.val (addRow i.val w) = w := by
  have hc := colors i
  generalize i.val = n at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [Nat.toUInt64,addRow] <;>
    (try literal_shifts) <;> bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
