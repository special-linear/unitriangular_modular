module

/-! # Lifting from size five to size six over the field of seven elements

The first ten digits of a column-major key encode a size-five matrix.
The remaining five give the strict last column. Only the former needs
a table of word length estimates. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.SevenBall

set_option autoImplicit false

abbrev R := Fin 7
abbrev Color := Fin 5
abbrev Step := Color × Bool
abbrev Path := List Step

def size : Nat := 282475249
def count : Nat := 16807

structure E where
  a01 : R
  a02 : R
  a12 : R
  a03 : R
  a13 : R
  a23 : R
  a04 : R
  a14 : R
  a24 : R
  a34 : R
  a05 : R
  a15 : R
  a25 : R
  a35 : R
  a45 : R
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

def zero : E := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def digit (k p : Nat) : R := ⟨k / p % 7, by omega⟩

def read (k : Nat) : E :=
  ⟨digit k 1, digit k 7, digit k 49,
   digit k 343, digit k 2401, digit k 16807,
   digit k 117649, digit k 823543, digit k 5764801,
   digit k 40353607, digit k 282475249, digit k 1977326743,
   digit k 13841287201, digit k 96889010407, digit k 678223072849⟩

@[inline] def base (b : E) : Nat :=
  1*b.a01.val + 7*b.a02.val + 49*b.a12.val + 343*b.a03.val +
    2401*b.a13.val + 16807*b.a23.val + 117649*b.a04.val +
    823543*b.a14.val + 5764801*b.a24.val + 40353607*b.a34.val

@[inline] def col (b : E) : Nat :=
  b.a05.val + 7*b.a15.val + 49*b.a25.val + 343*b.a35.val + 2401*b.a45.val

def mag (x : R) : Nat := min x.val (7 - x.val)

def normal (v : Nat) : Nat :=
  mag (digit v 1) + 7*mag (digit v 7) + 49*mag (digit v 49) +
    343*mag (digit v 343) + 2401*mag (digit v 2401)

def mul (b c : E) : E :=
  ⟨b.a01 + c.a01,
   b.a02 + c.a02 + b.a01 * c.a12,
   b.a12 + c.a12,
   b.a03 + c.a03 + b.a01 * c.a13 + b.a02 * c.a23,
   b.a13 + c.a13 + b.a12 * c.a23,
   b.a23 + c.a23,
   b.a04 + c.a04 + b.a01 * c.a14 + b.a02 * c.a24 + b.a03 * c.a34,
   b.a14 + c.a14 + b.a12 * c.a24 + b.a13 * c.a34,
   b.a24 + c.a24 + b.a23 * c.a34,
   b.a34 + c.a34,
   b.a05 + c.a05 + b.a01 * c.a15 + b.a02 * c.a25 + b.a03 * c.a35 + b.a04 * c.a45,
   b.a15 + c.a15 + b.a12 * c.a25 + b.a13 * c.a35 + b.a14 * c.a45,
   b.a25 + c.a25 + b.a23 * c.a35 + b.a24 * c.a45,
   b.a35 + c.a35 + b.a34 * c.a45,
   b.a45 + c.a45⟩

def mirror (b : E) : E :=
  ⟨b.a45, b.a35, b.a34, b.a25, b.a24,
   b.a23, b.a15, b.a14, b.a13, b.a12,
   b.a05, b.a04, b.a03, b.a02, b.a01⟩

/-- Solve one triangular system for each column of the inverse. -/
def inv (b : E) : E :=
  let c01 := -b.a01
  let c12 := -b.a12
  let c02 := -b.a02 - b.a01 * c12
  let c23 := -b.a23
  let c13 := -b.a13 - b.a12 * c23
  let c03 := -b.a03 - b.a01 * c13 - b.a02 * c23
  let c34 := -b.a34
  let c24 := -b.a24 - b.a23 * c34
  let c14 := -b.a14 - b.a12 * c24 - b.a13 * c34
  let c04 := -b.a04 - b.a01 * c14 - b.a02 * c24 - b.a03 * c34
  let c45 := -b.a45
  let c35 := -b.a35 - b.a34 * c45
  let c25 := -b.a25 - b.a23 * c35 - b.a24 * c45
  let c15 := -b.a15 - b.a12 * c25 - b.a13 * c35 - b.a14 * c45
  let c05 := -b.a05 - b.a01 * c15 - b.a02 * c25 - b.a03 * c35 - b.a04 * c45
  ⟨c01, c02, c12, c03, c13, c23, c04, c14, c24, c34,
   c05, c15, c25, c35, c45⟩

def sign (neg : Bool) : R := if neg then -1 else 1

def left (b : E) (s : R) : Color → E
  | 0 => { b with
      a01 := b.a01 + s
      a02 := b.a02 + s * b.a12
      a03 := b.a03 + s * b.a13
      a04 := b.a04 + s * b.a14
      a05 := b.a05 + s * b.a15 }
  | 1 => { b with
      a12 := b.a12 + s
      a13 := b.a13 + s * b.a23
      a14 := b.a14 + s * b.a24
      a15 := b.a15 + s * b.a25 }
  | 2 => { b with
      a23 := b.a23 + s
      a24 := b.a24 + s * b.a34
      a25 := b.a25 + s * b.a35 }
  | 3 => { b with
      a34 := b.a34 + s
      a35 := b.a35 + s * b.a45 }
  | 4 => { b with
      a45 := b.a45 + s }

def move (b : E) (t : Step) : E := left b (sign t.2) t.1

def run (w : Path) : E := w.foldl move zero

def reverse (w : Path) : Path := w.reverse.map fun t => (t.1,!t.2)

def steps : Path :=
  (List.finRange 5).flatMap fun i => [(i,false),(i,true)]

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && every p k

/-! ## Constructing the small ball

For generation only, precompute the changes in the key caused by
adding one column to its successor. Validation uses row moves directly. -/

def radix (i : Nat) := 7^i
def place (i : Nat) := 7^(i*(i+1)/2)

def replacement (i a b s : Nat) : Nat := Id.run do
  let mut v := ((b / radix i + s) % 7) * radix i
  for j in [0:i] do
    v := v + ((b / radix j + s*(a / radix j)) % 7) * radix j
  return place i * v

def changes (i : Nat) : Array Nat := Id.run do
  let mut v := Array.emptyWithCapacity (2*radix (2*i+1))
  for b in [0:radix (i+1)] do
    for a in [0:radix i] do
      v := v.push (replacement i a b 1)
      v := v.push (replacement i a b 6)
  return v

@[inline] def visit (a : ByteArray) (i : Nat) (d : UInt8) : ByteArray :=
  if a[i]! == 0 then a.set! i d else a

@[inline] def expand (a : ByteArray) (k l r w q : Nat) (t : Array Nat) (d : UInt8) : ByteArray :=
  let j := (k/l) % r
  let z := k - w*(j/q)
  visit (visit a (z+t[2*j]!) d) (z+t[2*j+1]!) d

def layer (a : ByteArray) (t : Vector (Array Nat) 4) (d : UInt8) : ByteArray := Id.run do
  let mut b := a
  for k in [0:size] do
    if b[k]! == d then
      b := expand b k 1 7 1 1 t[0] (d+1)
      b := expand b k 1 343 7 7 t[1] (d+1)
      b := expand b k 7 16807 343 49 t[2] (d+1)
      b := expand b k 343 823543 117649 343 t[3] (d+1)
  return b

def generate (depth : Nat) : ByteArray := Id.run do
  let t := Vector.ofFn (n := 4) fun i => changes i.val
  let mut b := ByteArray.emptyWithCapacity size
  for _ in [0:size] do b := b.push 0
  b := b.set! 0 1
  for d in [1:depth+1] do b := layer b t d.toUInt8
  return b

@[inline] def dist (a : ByteArray) (k : Nat) : Nat := a[k]!.toNat - 1

@[inline] def smaller (a : ByteArray) (b : E) (d : Nat) (i : Color) : Bool :=
  decide (dist a (base (left b 1 i)) < d) || decide (dist a (base (left b (-1) i)) < d)

def descends (a : ByteArray) (k : Nat) : Bool :=
  let b := read k
  let d := dist a k
  decide (d ≤ 19) && (k == 0 || smaller a b d 0 || smaller a b d 1 ||
    smaller a b d 2 || smaller a b d 3)

/-! ## Lifts of last columns

Choose two descending paths by scanning the signed moves in opposite
orders. The checks use their actual lengths and products, so the path
finder need not be trusted to minimize the length. -/

def next (v : Nat) (t : Step) : Nat := col (move (read (size*v)) t)

def radii : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity count
  for _ in [0:count] do a := a.push 0
  a := a.set! 0 1
  for d in [1:12] do
    for v in [0:count] do
      if a[v]! == d.toUInt8 then
        for t in steps do a := visit a (next v t) (d+1).toUInt8
  return a

def path (order : Path) (v : Nat) : Nat → Path
  | 0 => []
  | n+1 =>
    match order.find? (fun t => radii[next v t]! < radii[v]!) with
    | none => []
    | some t => t :: path order (next v t) n

structure Lift where
  first : Path
  last : Path
  build : E
  clear : E
  other : E
  deriving Inhabited

def plan (v : Nat) : Lift :=
  let w := path steps v 11
  let u := path steps.reverse v 11
  ⟨w,u,run (reverse w),run w,run u⟩

def plans : Vector Lift 16807 := Vector.ofFn fun i => plan i.val

@[inline] def get (v : Nat) := plans[v%16807]

def good (v : Nat) : Bool :=
  let p := get v
  col p.build == v && p.first.length == (get (normal v)).first.length

def difficult : Vector (List Lift) 20 :=
  Vector.ofFn fun d => ((List.range count).filter fun v =>
    normal v == v && decide (25 < d.val + (get v).first.length)).map get

def short (a : ByteArray) (g : E) (budget t : Nat) : Bool :=
  let p := get (col g)
  decide (p.first.length < t) ||
    (let r := mul p.clear g
     col r == 0 && decide (dist a (base r) + p.first.length ≤ budget)) ||
    (let r := mul p.other g
     col r == 0 && decide (dist a (base r) + p.last.length ≤ budget))

def test (a : ByteArray) (g : E) (budget t : Nat) : Bool :=
  short a (mirror g) budget t ||
    (let h := inv g
     short a h budget t || short a (mirror h) budget t) || short a g budget t

def solves (a : ByteArray) (g : E) (budget : Nat) : Nat → Bool
  | 0 => test a g budget 0
  | depth+1 => test a g budget 0 ||
    (decide (0 < budget) &&
      (steps.any (fun i => solves a (move g i) (budget-1) depth) ||
        steps.any (fun i => solves a (move (mirror g) i) (budget-1) depth)))

/-- Independent signs on the first five coordinates, with the sixth fixed. -/
def flip (k : Nat) (g : E) : E :=
  ⟨sign (k.testBit 0) * g.a01 * sign (k.testBit 1),
   sign (k.testBit 0) * g.a02 * sign (k.testBit 2),
   sign (k.testBit 1) * g.a12 * sign (k.testBit 2),
   sign (k.testBit 0) * g.a03 * sign (k.testBit 3),
   sign (k.testBit 1) * g.a13 * sign (k.testBit 3),
   sign (k.testBit 2) * g.a23 * sign (k.testBit 3),
   sign (k.testBit 0) * g.a04 * sign (k.testBit 4),
   sign (k.testBit 1) * g.a14 * sign (k.testBit 4),
   sign (k.testBit 2) * g.a24 * sign (k.testBit 4),
   sign (k.testBit 3) * g.a34 * sign (k.testBit 4),
   sign (k.testBit 0) * g.a05,
   sign (k.testBit 1) * g.a15,
   sign (k.testBit 2) * g.a25,
   sign (k.testBit 3) * g.a35,
   sign (k.testBit 4) * g.a45⟩

def exceptional (keys : List Nat) (g : E) : Bool :=
  keys.any fun k => (List.range 32).any fun s =>
    let b := flip s (read k)
    g == b || g == mirror b || g == inv b || g == mirror (inv b)

/-- A possible counterexample was chosen with the least column cost
among all matrices of its length. This restriction applies only at the
root, before any move is made. -/
def lift (a : ByteArray) (keys : List Nat) (k : Nat) : Bool :=
  let d := dist a k
  if h : d < 20 then
    let b := read k
    (difficult[d]).all fun p =>
      let y := mul p.build b
      test a y 25 p.first.length || solves a y 25 1 || exceptional keys y ||
        solves a y 25 3 || solves a y 25 5
  else false

def certificate (keys : List Nat) (depth : Nat) : Bool :=
  let a := generate depth
  every good count && every (descends a) size && every (lift a keys) size

end UnitriangularModularDiameter.Exact.SevenBall
