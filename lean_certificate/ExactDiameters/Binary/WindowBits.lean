module

public import BinaryWindow
import Std.Tactic.BVDecide

/-! # Bit identities for two successive binary sweeps -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def cells : List (Nat × Nat) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7),(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8),(0,9),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)]

def Above (p : Nat → Nat → Prop) : Prop :=
  ∀ c ∈ cells, p c.1 c.2

theorem Above.apply {p : Nat → Nat → Prop} (hp : Above p) (i j : Fin 10) (h : i < j) :
    p i.val j.val := by
  have full : ∀ i j : Fin 10, i < j → (i.val,j.val) ∈ cells := by decide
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

set_option linter.unusedSimpArgs false in
theorem mirrorBits (g : Key) :
    Above (fun i j => entry (mirror g) i j = entry g (9-j) (9-i)) := by
  cases g
  simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,
    mirror,entry,bit,flip,swap]
  literal_shifts
  bv_decide

def upper (g : Key) (i j : Nat) : Bool :=
  if i < j then entry g i j else decide (i = j)

def dot (b g : Key) (i j : Nat) :=
  (upper b i 0 && upper g 0 j) ^^
  (upper b i 1 && upper g 1 j) ^^
  (upper b i 2 && upper g 2 j) ^^
  (upper b i 3 && upper g 3 j) ^^
  (upper b i 4 && upper g 4 j) ^^
  (upper b i 5 && upper g 5 j) ^^
  (upper b i 6 && upper g 6 j) ^^
  (upper b i 7 && upper g 7 j) ^^
  (upper b i 8 && upper g 8 j) ^^
  (upper b i 9 && upper g 9 j)

set_option linter.unusedSimpArgs false in
theorem invBits (g : Key) :
    Above (fun i j => dot (inverse g) g i j = false) := by
  cases g
  simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,dot,upper,
    entry,bit,inverse,inverse9,extendInv,applyCol,columns,units,triangle]
  literal_shifts
  bv_decide

private theorem nine_cases : ∀ i : Fin 9,
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by decide

set_option linter.unusedSimpArgs false in
theorem stepBits (g : Key) (c : Fin 9) :
    Above (fun i j => entry (move g c) i j =
      (if i == c.val then entry g i j ^^ upper g (i+1) j else entry g i j)) := by
  cases g
  unfold move
  have hc := nine_cases c
  generalize c.val = n at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,upper,
      Nat.toUInt64,move9,moveCol,entry,bit,triangle,units] <;>
    (try literal_shifts) <;> bv_decide

set_option linter.unusedSimpArgs false in
theorem elementary (c : Fin 9) (x v : W) :
    move9 c.val (move9 c.val x) = x ∧ moveCol c.val (moveCol c.val v) = v ∧
    (move9 c.val x >>> 56 = move9 c.val ((x >>> 56) <<< 56) >>> 56) ∧
    (moveCol c.val v &&& 511 = moveCol c.val (v &&& 511) &&& 511) := by
  have hc := nine_cases c
  generalize c.val = n at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [Nat.toUInt64,move9,moveCol,triangle,units] <;>
    (try literal_shifts) <;> bv_decide

set_option linter.unusedSimpArgs false in
theorem restoreBits (x : W) (h : x >>> 56 = 0) :
    Above (fun i j => entry (embed (spread (gather x))) i j = entry (embed x) i j) := by
  simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,
    entry,embed,bit,spread,gather]
  literal_shifts
  bv_decide

theorem gather_bound (x : W) : gather x < 268435456 := by
  unfold gather
  bv_decide

theorem last_bound (x : W) : x >>> 56 < 256 := by bv_decide

theorem col_bound (v : W) : v &&& 511 < 512 := by bv_decide

theorem spread_clear (x : W) : spread x >>> 56 = 0 := by
  unfold spread
  bv_decide

theorem move_clear (x : W) (h : x >>> 56 = 0) (i : Fin 7) : move9 i.val x >>> 56 = 0 := by
  have cases' : ∀ u : Fin 7, u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 5 ∨ u.val = 6 := by decide
  have hi := cases' i
  generalize i.val = n at hi ⊢
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [Nat.toUInt64,move9,triangle,units] <;>
    (try literal_shifts) <;> bv_decide

set_option linter.unusedSimpArgs false in
theorem flipBits (x : W) :
    Above (fun i j => j < 9 →
      entry (embed (flip x)) i j = entry (embed x) (8-j) (8-i)) := by
  simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,
    entry,embed,bit,flip,swap]
  literal_shifts
  bv_decide

def dense (x : W) : Key :=
  ⟨spread x ||| ((x >>> 28) <<< 56), (x >>> 36) &&& 511⟩

set_option linter.unusedSimpArgs false in
theorem denseBits (x : W) :
    Above (fun i j => entry (dense x) i j = bit x (j * (j-1) / 2 + i)) := by
  simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,
    entry,dense,bit,spread]
  literal_shifts
  bv_decide

set_option linter.unusedSimpArgs false in
theorem clearBits (x v : W) (h : v &&& 511 = 0) :
    Above (fun i j => entry ⟨x,v⟩ i j = entry (embed x) i j) := by
  simp +decide only [Above,cells,List.forall_mem_cons,List.not_mem_nil,entry,embed,bit]
  literal_shifts
  bv_decide

theorem flip_flip (x : W) : flip (flip x) = x := by
  unfold flip swap
  bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep
