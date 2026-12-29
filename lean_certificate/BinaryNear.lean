module

public import BinaryTower

/-! # Binary column estimates and checks at adjacent matrices -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

@[inline] def low (a : ByteArray) (g : Wide) (budget depth : Nat) :=
  let p := at11 g
  decide (53 + p.cost ≤ budget) ||
    (decide (p.cost ≤ budget) && solves a (p.down.act (front g)) (budget-p.cost) depth)

@[inline] def test11 (a : ByteArray) (g : Wide) (budget depth : Nat) :=
  low a g budget depth || low a (mirror11 g) budget depth ||
    let y := inverse11 g
    low a y budget depth || low a (mirror11 y) budget depth

def steps11 := List.finRange 10

def near (a : ByteArray) (g : Wide) (budget : Nat) : Nat → Bool
  | 0 => test11 a g budget 0
  | d+1 => test11 a g budget 0 || (decide (0 < budget) &&
      (steps11.any (fun i => near a (move11 g i) (budget-1) d) ||
        let y := mirror11 g
        steps11.any (fun i => near a (move11 y i) (budget-1) d)))

def recorded (keys : List Nat) (g : Wide) :=
  let key := (pack11 g).toNat
  decide (key < 2^55) && keys.contains key

def known (keys : List Nat) (g : Wide) :=
  recorded keys g || recorded keys (mirror11 g) ||
    let a := inverse11 g
    recorded keys a || recorded keys (mirror11 a)

/-- Ignore immediate cancellations and skip orders of commuting letters
already tried in the other order. A letter next to the newly used one
can become useful again. -/
@[inline] def nextBlocked (blocked : W) (i : Fin 10) :=
  let b := (1 : W) <<< i.val.toUInt64
  let neighbors := (b >>> (1 : W)) ||| (b <<< (1 : W))
  ((blocked ||| (b - (1 : W))) &&& (~~~neighbors)) ||| b

/-- Try a fixed number of left steps, debiting each letter before
passing the remaining budget to the next test. -/
def prefixSearch (test : Wide → Nat → Bool) (g : Wide) (budget : Nat) (blocked : W) : Nat → Bool
  | 0 => test g budget
  | n+1 => decide (0 < budget) && steps11.any fun i =>
      blocked &&& ((1 : W) <<< i.val.toUInt64) == 0 &&
        prefixSearch test (move11 g i) (budget-1) (nextBlocked blocked i) n

/-- Split the steps between the two ends of the word. Reflection
turns the second group of steps into left multiplications again. -/
def endSearch (a : ByteArray) (g : Wide) (budget width depth : Nat) :=
  (List.range (width+1)).any fun j =>
    prefixSearch (fun x k =>
      prefixSearch (fun y r => test11 a y r depth) (mirror11 x) k 0 (width-j)) g budget 0 j

/-- First try inexpensive column reductions. For the remaining cases
also allow a short search after the outer column is cleared. -/
def longerChecks (a : ByteArray) (g : Wide) (budget : Nat) :=
  ([(3,0),(4,0),(5,0),(6,0),(3,1),(7,0),(4,1),(8,0),(5,1)] : List (Nat × Nat)).any
    fun t => endSearch a g budget t.1 t.2

def finish11 (a : ByteArray) (keys : List Nat) (g : Wide) :=
  test11 a g 64 0 || test11 a g 64 1 || near a g 64 1 ||
    endSearch a g 64 2 0 || known keys g || longerChecks a g 64

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
