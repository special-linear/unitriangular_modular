module

public import BinaryBall
public import Slices

/-! # Column operations in characteristic two

The leading nine rows and columns occupy one machine word. Byte j stores
the entries above the diagonal in column j + 1. A separate nine-bit
column extends the matrix to size ten. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

abbrev W := UInt64

structure Key where
  x : W
  v : W
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

def triangle : W := 0xff7f3f1f0f070301
def units : W := 0x0101010101010101

@[inline] def bit (x : W) (i : Nat) : Bool := x >>> i.toUInt64 &&& 1 == 1

@[inline] def entry (g : Key) (i j : Nat) : Bool :=
  if j == 9 then bit g.v i else bit g.x (8*(j-1)+i)

@[inline] def embed (x : W) : Key := ⟨x,0⟩

@[inline] def col9 (x : W) : Nat := (x >>> 56).toNat
@[inline] def col10 (g : Key) : Nat := (g.v &&& 511).toNat

/-- Conversion between the seven short columns and the dense 28-bit key. -/
@[inline] def spread (v : W) : W :=
  ((v &&& 1) <<< 0) |||
  ((v &&& 6) <<< 7) |||
  ((v &&& 56) <<< 13) |||
  ((v &&& 960) <<< 18) |||
  ((v &&& 31744) <<< 22) |||
  ((v &&& 2064384) <<< 25) |||
  ((v &&& 266338304) <<< 27)

@[inline] def gather (x : W) : W :=
  ((x >>> 0) &&& (1 : W)) |||
  ((x >>> 7) &&& (6 : W)) |||
  ((x >>> 13) &&& (56 : W)) |||
  ((x >>> 18) &&& (960 : W)) |||
  ((x >>> 22) &&& (31744 : W)) |||
  ((x >>> 25) &&& (2064384 : W)) |||
  ((x >>> 27) &&& (266338304 : W))

def read (k : Nat) : Key :=
  let v := k.toUInt64
  ⟨spread v ||| ((v >>> 28) <<< 56), (v >>> 36) &&& 511⟩

@[inline] def swap (x m s : W) : W :=
  let u := (x ^^^ (x >>> s)) &&& m
  x ^^^ u ^^^ (u <<< s)

@[inline] def flip (x : W) :=
  let y := swap x 0x0055005500550055 9
  let z := swap y 0x0000333300003333 18
  swap z 0x000000000f0f0f0f 36

def mirror (g : Key) : Key :=
  let y := flip g.x
  ⟨((y &&& 0x007f7f7f7f7f7f7f) <<< 9) ||| flip ((g.v >>> 1) <<< 56),
    ((y >>> 56) <<< 1) ||| (g.v &&& 1)⟩

@[inline] def move9 (i : Nat) (x : W) :=
  if i < 8 then
    let j := i.toUInt64
    x ^^^ ((1 <<< (9*j)) ||| ((x >>> 1) &&& (units <<< j) &&& triangle))
  else x

@[inline] def moveCol (i : Nat) (v : W) :=
  v ^^^ (((v ||| 512) >>> 1) &&& (1 <<< i.toUInt64))

@[inline] def move (g : Key) (i : Fin 9) : Key := ⟨move9 i.val g.x,moveCol i.val g.v⟩

/-- Extend the triangular inverse by adding one completed column to
the later columns in which its pivot occurs. -/
@[inline] def extendInv (x y j : W) :=
  let choose := ((x >>> j) &&& units) * 255
  let col := ((y >>> (8*(j-1))) &&& 255) * units
  y ^^^ (choose &&& col)

@[inline] def inverse9 (x : W) :=
  let x := x &&& triangle
  let y := extendInv x x 1
  let y := extendInv x y 2
  let y := extendInv x y 3
  let y := extendInv x y 4
  let y := extendInv x y 5
  let y := extendInv x y 6
  extendInv x y 7

@[inline] def columns (v : W) :=
  let a := (v ||| (v <<< 28)) &&& 0x0000000f0000000f
  let b := (a ||| (a <<< 14)) &&& 0x0003000300030003
  ((b ||| (b <<< 7)) &&& units) * 255

@[inline] def applyCol (y v : W) :=
  let a := y &&& columns ((v >>> 1) &&& 255)
  let b := a ^^^ (a >>> 32)
  let c := b ^^^ (b >>> 16)
  v ^^^ ((c ^^^ (c >>> 8)) &&& 255)

def inverse (g : Key) : Key :=
  let y := inverse9 g.x
  ⟨y,applyCol y g.v⟩

def shade (g : Key) : Bool :=
  let x := g.x
  bit x 0 ^^ bit x 9 ^^ bit x 18 ^^ bit x 27 ^^ bit x 36 ^^
    bit x 45 ^^ bit x 54 ^^ bit x 63 ^^ bit g.v 8

abbrev Path := List (Fin 9)

def path (v n : Nat) : Path :=
  let active := (List.finRange 9).filter fun i => decide (i.val < n) && v % (2^(i.val+1)) != 0
  (active.reverse.filter fun i => !v.testBit i.val) ++ active

def run (x : W) : Path → W
  | [] => x
  | i :: is => run (move9 i.val x) is

def travel (g : Key) (w : Path) := w.foldl move g

structure Lift where
  cost : Nat
  col : W
  down : Path
  up : Path
  deriving Inhabited

def prepare (n v : Nat) : Lift :=
  let w := path v n
  ⟨w.length,v.toUInt64,w,w.reverse⟩

def plans9 : Vector Lift 256 := Vector.ofFn fun i => prepare 8 i.val
def plans10 : Vector Lift 512 := Vector.ofFn fun i => prepare 9 i.val

@[inline] def plan9 (x : W) := plans9.toArray[col9 x]!
@[inline] def plan10 (g : Key) := plans10.toArray[col10 g]!

/-- Clearing a column is independent of every preceding column. -/
def valid9 (i : Nat) : Bool :=
  let p := plans9.toArray[i]!
  col9 (run (i.toUInt64 <<< 56) p.down) == 0

def valid10 (i : Nat) : Bool :=
  let p := plans10.toArray[i]!
  col10 (travel ⟨0,i.toUInt64⟩ p.down) == 0

def valid : Bool := BinaryBall.every valid9 256 && BinaryBall.every valid10 512

end UnitriangularModularDiameter.Exact.DoubleSweep
