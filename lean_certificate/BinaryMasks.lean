module

public import BinaryBorder

/-! # Bit masks for compatible boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- A mask has sixteen bits. Its lower eight refer to corner zero.
The upper eight refer to corner one. Within a byte the index gives
the three nearest entries of the opposite boundary. -/
@[inline] def setBit (i : W) : W := 1 <<< i
@[inline] def hasBit (x i : W) := (x >>> i) &&& (1 : W) == 1
@[inline] def slot (r z : W) := (r &&& (7 : W)) ||| (z <<< (3 : W))

def shadeMask (large : Bool) (t : Nat) (i x : W) :=
  ((List.range 16).filter fun k =>
    let r := k.toUInt64 &&& (7 : W)
    let z := k.toUInt64 >>> (3 : W)
    decide (t ≤ getCost large (offset large i) +
      getCost large ((x <<< (1 : W)) ||| (z ^^^ mixBit (r &&& i))))).foldl
        (fun m j => m ||| setBit j.toUInt64) (0 : W)

abbrev Stencil (large : Bool) := Vector (Vector W (count large)) 8

def stencil (large : Bool) (t : Nat) : Stencil large :=
  Vector.ofFn fun i => Vector.ofFn fun x => shadeMask large t i.val.toUInt64 x.val.toUInt64

variable (large : Bool)

@[inline] def readMask (s : Stencil large) (i : Nat) (x : W) :=
  s.toArray[i]!.toArray[x.toNat]!

/-- Columns one and two of the reversed tail can be tabulated once
for the whole search. The third is added by changing the vector index. -/
def panelCount : Nat := if large then 32768 else 8192
@[inline] def panelIndex (h : W) :=
  if large then (((h >>> (56 : W)) <<< (7 : W)) ||| ((h >>> (48 : W)) &&& (127 : W))).toNat
  else ((((h >>> (48 : W)) &&& (127 : W)) <<< (6 : W)) ||| ((h >>> (40 : W)) &&& (63 : W))).toNat

@[inline] def pivot1 (p : W) :=
  if large then (p >>> (7 : W)) ||| (256 : W) else (p >>> (6 : W)) ||| (128 : W)

@[inline] def pivot2 (p : W) :=
  if large then (p &&& (127 : W)) ||| (128 : W) else (p &&& (63 : W)) ||| (64 : W)

@[inline] def four (s : Stencil large) (i : Nat) (p x : W) :=
  let a := pivot1 large p
  let b := pivot2 large p
  readMask large s i x &&& readMask large s (i+1) (x ^^^ a) &&&
    readMask large s (i+2) (x ^^^ b) &&& readMask large s (i+3) (x ^^^ a ^^^ b)

structure Panel (large : Bool) where
  first : Vector W (count large)
  second : Vector W (count large)
  choices : List Nat
  deriving Inhabited

def panel (s : Stencil large) (p : W) : Panel large :=
  let a := Vector.ofFn (n := count large) fun j => four large s 0 p j.val.toUInt64
  let b := Vector.ofFn (n := count large) fun j => four large s 4 p j.val.toUInt64
  ⟨a,b,(List.range (count large)).filter fun i => a.toArray[i]! != 0⟩

abbrev Panels := Vector (Panel large) (panelCount large)

def panels (t : Nat) : Panels large :=
  let s := stencil large t
  Vector.ofFn fun j => panel large s j.val.toUInt64

@[inline] def getPanel (ps : Panels large) (h : W) := ps.toArray[panelIndex large h]!

@[inline] def enabled (p : Panel large) (c v : W) :=
  p.first.toArray[v.toNat]! &&& p.second.toArray[(v ^^^ c).toNat]!

/-- Both values of the corner are allowed until the last test. -/
@[inline] def eraseCorner (m : W) := (m ||| (m >>> (8 : W))) &&& (255 : W)

structure Edge where
  v : W
  a : W
  direct : W
  back : W
  deriving Inhabited

def collect (ps : Panels large) (h u : W) :=
  let p := getPanel large ps h
  let q := getPanel large ps u
  let c := tail3 large h
  let d := tail3 large u
  p.choices.foldl (fun (l : List Edge) i =>
    let x := i.toUInt64
    let m := enabled large p c x
    if m == 0 then l else
      let y := applyCol u x
      let n := enabled large q d y
      if n == 0 then l else Edge.mk x y m n :: l) []

def choicesFor (b : Nat) :=
  (List.range 8).filter fun j => hasBit b.toUInt64 j.toUInt64

def activeIds := Vector.ofFn (n := 256) fun i => choicesFor i.val
@[inline] def options (m : W) := activeIds.toArray[(eraseCorner m).toNat]!

def table (l : List Edge) :=
  l.foldl (fun (a : Array (List Edge)) x =>
    let i := ((x.v &&& (7 : W)) ||| ((x.a &&& (7 : W)) <<< (3 : W))).toNat
    a.modify i (x :: ·)) (Array.replicate 64 [])

@[inline] def compatible (x y : Edge) :=
  ((x.direct >>> (y.v &&& (7 : W))) &&& (y.direct >>> (x.v &&& (7 : W)))) &&& (257 : W)

@[inline] def accepts (f : W → W → W → Bool) (x y : Edge) :=
  ((x.back >>> (y.a &&& (7 : W))) &&& (y.back >>> (x.a &&& (7 : W)))) &&& (257 : W) == 0 ||
    let m := compatible x y
    (m &&& (1 : W) == 0 || f x.v y.v 0) && (m &&& (256 : W) == 0 || f x.v y.v 1)

def cross (f : W → W → W → Bool) (xs ys : List Edge) :=
  let a := table ys
  xs.all fun x =>
    (options x.direct).all fun i => (options x.back).all fun j =>
      a[i+8*j]!.all (accepts f x)

def borders (ps : Panels large) (f : W → W → W → W → Bool) (i : Nat) :=
  let h := unpack i.toUInt64
  let r := reflectInner large h
  decide (r < h) ||
    let u := inverse9 h
    let s := reflectInner large u
    decide (u < h) || decide (s < h) ||
      cross (f h) (collect large ps h u) (collect large ps r s)

def exhaust (t depth : Nat) (f : W → W → W → W → Bool) :=
  Slices.all (borders large (panels large t) f) 0 (2 ^ dim large) depth

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
