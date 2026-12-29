module

/-! # A binary distance table with a local descent check

The low 28 bits encode the leading block of size eight in column order.
Bits 28 through 35 encode the last column in size nine. A row addition
toggles the adjacent bit and adds the rest of the source row by XOR. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BinaryBall

set_option autoImplicit false

def mask : Nat → Nat
  | 0 => 270566474
  | 1 => 541132944
  | 2 => 1082265856
  | 3 => 2164531200
  | 4 => 4329046016
  | 5 => 8657043456
  | 6 => 17179869184
  | 7 => 0
  | _ => 0

def adjacent : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 32
  | 3 => 512
  | 4 => 16384
  | 5 => 1048576
  | 6 => 134217728
  | 7 => 34359738368
  | _ => 0

@[inline] def move (i k : Nat) : Nat :=
  k ^^^ (adjacent i ||| ((k >>> 1) &&& mask i))

def size : Nat := 268435456

/-- A zero byte is initially an unvisited vertex. Protect the identity
while propagating distances across successive frontiers. -/
@[inline] def visit (a : ByteArray) (i : Nat) (d : UInt8) : ByteArray :=
  if a[i]! == 0 then a.set! i d else a

def layer (a : ByteArray) (d : UInt8) : ByteArray := Id.run do
  let mut b := a
  for i in [0:size] do
    if b[i]! == d then
      b := visit b (move 0 i) (d+1)
      b := visit b (move 1 i) (d+1)
      b := visit b (move 2 i) (d+1)
      b := visit b (move 3 i) (d+1)
      b := visit b (move 4 i) (d+1)
      b := visit b (move 5 i) (d+1)
      b := visit b (move 6 i) (d+1)
  return b

def generate (depth : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity size
  for _ in [0:size] do b := b.push 0
  b := b.set! 0 1
  for d in [1:depth+1] do b := layer b d.toUInt8
  return b

/-- A bounded universal test without allocating the list of indices. -/
def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && every p k

@[inline] def distance (a : ByteArray) (k : Nat) : Nat := a[k]!.toNat - 1

@[inline] def smaller (a : ByteArray) (k d i : Nat) : Bool :=
  decide (distance a (move i k) < d)

def descends (a : ByteArray) (k : Nat) : Bool :=
  let d := distance a k
  decide (d ≤ 34) &&
    (k == 0 || smaller a k d 0 || smaller a k d 1 || smaller a k d 2 ||
      smaller a k d 3 || smaller a k d 4 || smaller a k d 5 || smaller a k d 6)

def validate (a : ByteArray) : Bool := every (descends a) size

abbrev Path := List (Fin 8)

def run (k : Nat) (w : Path) : Nat := w.foldl (fun x i => move i.val x) k

/-- Fill the holes below the first nonzero entry, then clear the column. -/
def path (v : Nat) : Path :=
  let active := (List.finRange 8).filter fun i => v % (2^(i.val+1)) != 0
  (active.reverse.filter fun i => !v.testBit i.val) ++ active

def paths : Vector Path 256 := Vector.ofFn fun i => path i.val

def difficult : Vector (List Path) 35 := Vector.ofFn fun d =>
  ((List.finRange 256).map fun v => paths[v.val]).filter fun w => decide (43 < d.val + w.length)

/-- The exchange of rows and columns across the antidiagonal. -/
def mirrorPos : Vector Nat 36 := #v[35, 34, 27, 33, 26, 20, 32, 25, 19, 14, 31, 24, 18, 13, 9, 30, 23, 17, 12, 8, 5, 29, 22, 16, 11, 7, 4, 2, 28, 21, 15, 10, 6, 3, 1, 0]

def weights : Vector Nat 36 := Vector.ofFn fun i => 2^i.val

def reflectBits (k : Nat) : Nat :=
  (List.finRange 36).foldl (fun t i =>
    if k.testBit mirrorPos[i.val] then t ||| weights[i.val] else t) 0

def strip (a : ByteArray) (k budget : Nat) : Bool :=
  let w := paths[(k >>> 28) % 256]
  let r := run k w
  decide (r < size) && decide (distance a r + w.length ≤ budget)

/-- Record the same row operations on the identity. When the original
key reaches zero the second key represents its inverse. -/
def inverseStep (s : Nat × Nat) (w : Path) : Nat × Nat := (run s.1 w, run s.2 w)

def inversePair (k : Nat) : Nat × Nat :=
  (List.range 8).reverse.foldl (fun s i =>
    let v := (s.1 >>> (i*(i+1)/2)) % (2^(i+1))
    inverseStep s (paths[v % 256].filter fun j => decide (j.val ≤ i))) (k,0)

def test (a : ByteArray) (k budget : Nat) : Bool :=
  strip a k budget || strip a (reflectBits k) budget ||
  let s := inversePair k
  s.1 == 0 && (strip a s.2 budget || strip a (reflectBits s.2) budget)

/-- Use either end of the word for the next move. -/
def solves (a : ByteArray) (k budget : Nat) : Nat → Bool
  | 0 => test a k budget
  | depth+1 => test a k budget ||
    (decide (0 < budget) &&
      ((List.finRange 8).any (fun i => solves a (move i.val k) (budget-1) depth) ||
        (List.finRange 8).any (fun i => solves a (move i.val (reflectBits k)) (budget-1) depth)))

def lift (a : ByteArray) (k : Nat) : Bool :=
  let d := distance a k
  if h : d < 35 then
    (difficult[d]).all fun w =>
      let y := run k w.reverse
      solves a y 43 2 || solves a y 43 4 || solves a y 43 7
  else false

def certificate (depth : Nat) : Bool :=
  let a := generate depth
  validate a && every (lift a) size

end UnitriangularModularDiameter.Exact.BinaryBall
