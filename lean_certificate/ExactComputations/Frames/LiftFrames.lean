module

public import Slices

/-! # A row and an inner block as coordinates on the last-column kernel

The parameter k counts the inner vertices, and the ring has order q + 1.
For each block we store one entry per row up to negation. Equal lengths
may have several addresses. Checking a local descent from every stored
entry avoids assuming uniqueness of the chosen addresses. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

abbrev Step (k : Nat) := Fin (k+1) × Bool
abbrev Path (k : Nat) := List (Step k)
def width (k q : Nat) := (q+1)^k
def count (k q : Nat) := (q+1)^(k+1)
def blocks (k q : Nat) := (q+1)^(k*(k-1)/2)
def tops (k q : Nat) := (q+1)^(k-1)
def innerSigns (k : Nat) := 2^(k-1)
def signs (k : Nat) := 2^(k+1)

/-- Concrete coordinate calculations. The compatibility laws are proved
separately so these operations can be compiled without the group library. -/
structure Ops (k q : Nat) (E : Type) where
  zero : E
  col : E → Nat
  row : E → Nat
  block : E → Nat
  join : Nat → Nat → E
  column : Nat → E
  normal : Nat → Nat
  read : Nat → E
  move : E → Step k → E
  inv : E → E
  mul : E → E → E
  mirror : E → E
  flip : Nat → E → E
  top : E → Nat
  first : Nat → E
  withRow : E → Nat → E
  withCorner : E → E → E
  weight : E → Nat
  shade : E → Nat

variable {k q : Nat} {E : Type} (o : Ops k q E)

def all (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p i && all p i

def steps (k : Nat) : Path k :=
  (List.finRange (k+1)).flatMap fun i => [(i,false),(i,true)]

def middle (k : Nat) : Path k :=
  (steps k).filter fun i => decide (0 < i.1.val ∧ i.1.val < k)

def undo (w : Path k) : Path k := w.reverse.map fun t => (t.1,!t.2)
def run (w : Path k) : E := w.foldl o.move o.zero

@[inline] def atV {n : Nat} {α : Type} [Inhabited α] (v : Vector α n) (i : Nat) : α :=
  v.toArray[i]!

structure Address where
  id : Nat
  mask : Nat
  deriving Inhabited

structure Chart where
  reps : Array Nat
  rows : Array Nat
  map : Array Address
  ranks : Array (Array Nat)
  deriving Inhabited

def orientBlock (h s : Nat) : Nat := o.block (o.flip (2*s) (o.join h 0))
def orientRow (r s : Nat) : Nat := o.row (o.flip (2*s) (o.join 0 r))

def chart : Chart := Id.run do
  let mut reps := #[]
  let mut map := Array.replicate (blocks k q) (Address.mk (blocks k q) 0)
  for h in [0:blocks k q] do
    if map[h]!.id == blocks k q then
      for s in [1:innerSigns k] do
        map := map.set! (orientBlock o h s) ⟨reps.size,s⟩
      map := map.set! h ⟨reps.size,0⟩
      reps := reps.push h
  let mut rows := #[]
  let mut ix := Array.replicate (width k q) 0
  for r in [0:width k q] do
    let t := o.row (o.flip 1 (o.join 0 r))
    if r ≤ t then
      ix := (ix.set! t rows.size).set! r rows.size
      rows := rows.push r
  let ranks := Array.ofFn (n := innerSigns k) fun s =>
    Array.ofFn (n := width k q) fun r => ix[orientRow o r.val s.val]!
  return ⟨reps,rows,map,ranks⟩

@[inline] def address (c : Chart) (h : Nat) := c.map[h]!
@[inline] def rank (c : Chart) (s r : Nat) := c.ranks[s]![r]!
@[inline] def atRow (c : Chart) (a : Address) (r : Nat) :=
  a.id*c.rows.size + rank c a.mask r
@[inline] def index (c : Chart) (h r : Nat) := atRow c (address c h) r

def checkBlock (c : Chart) (h : Nat) : Bool :=
  let a := address c h
  decide (a.id < c.reps.size) && decide (a.mask < innerSigns k) &&
    orientBlock o h a.mask == c.reps[a.id]!

def checkRow (c : Chart) (s r : Nat) : Bool :=
  let i := rank c s r
  let b := o.join 0 r
  decide (i < c.rows.size) &&
    (o.row (o.flip (2*s) b) == c.rows[i]! || o.row (o.flip (2*s+1) b) == c.rows[i]!)

def chartOK (c : Chart) : Bool :=
  Slices.all (checkBlock o c) 0 (blocks k q) 3 &&
    all (fun s => all (checkRow o c s) (width k q)) (innerSigns k)

@[inline] def visit (a : ByteArray) (i : Nat) (d : UInt8) : ByteArray :=
  if a[i]! == 0 then a.set! i d else a

def emptyBytes (n : Nat) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push 0
  return a

@[inline] def dist (a : ByteArray) (i : Nat) := a[i]!.toNat - 1
@[inline] def estimate (c : Chart) (a : ByteArray) (b : E) :=
  dist a (index c (o.block b) (o.row b))

/-- The first generator changes a row by the first row of the block.
All other generators of the subgroup leave the row unchanged. -/
abbrev Perm (c : Chart) := Vector Nat c.rows.size
abbrev Turns (c : Chart) (k q : Nat) := Vector (Perm c × Perm c) (tops k q)
abbrev Signs (c : Chart) (k : Nat) := Vector (Perm c) (innerSigns k)

def turns (c : Chart) : Turns c k q :=
  Vector.ofFn fun i =>
    let f (n : Bool) : Perm c := Vector.ofFn fun j =>
      let b := o.withRow (o.first i.val) c.rows[j.val]!
      rank c 0 (o.row (o.move b (0,n)))
    (f false,f true)

def shifts (c : Chart) (k : Nat) : Signs c k :=
  Vector.ofFn fun s => Vector.ofFn fun j => rank c s.val c.rows[j.val]!

structure Edge (c : Chart) where
  off : Nat
  shift : Perm c
  deriving Inhabited

structure Route (c : Chart) where
  targets : List (Edge c)
  plus : Perm c
  minus : Perm c
  deriving Inhabited

def route (c : Chart) (t : Turns c k q) (u : Signs c k) (h : Nat) : Route c :=
  let g := o.join h 0
  let cols := (middle k).map fun i =>
    let a := address c (o.block (o.move g i))
    Edge.mk (a.id*c.rows.size) (atV u a.mask)
  let w := atV t (o.top g)
  ⟨cols,w.1,w.2⟩

structure Links (c : Chart) where
  edges : Route c
  symmetries : Array (Perm c)
  deriving Inhabited

def routes (c : Chart) : Array (Links c) :=
  let t := turns o c
  let u := shifts c k
  c.reps.map fun h =>
    let sym := ((List.range (innerSigns k)).drop 1).filter (fun s => orientBlock o h s == h)
    ⟨route o c t u h,(sym.map (atV u)).toArray⟩

def layer (c : Chart) (t : Array (Links c)) (a : ByteArray) (d : UInt8) : ByteArray := Id.run do
  let mut a := a
  for i in [0:c.reps.size] do
    let r := t[i]!
    let z := i*c.rows.size
    if !r.symmetries.isEmpty then
      for j in [0:c.rows.size] do
        if a[z+j]! == d then
          for m in r.symmetries do a := a.set! (z+atV m j) d
    for j in [0:c.rows.size] do
      if a[z+j]! == d then
        a := visit a (z+atV r.edges.plus j) (d+1)
        a := visit a (z+atV r.edges.minus j) (d+1)
        for t in r.edges.targets do a := visit a (t.off+atV t.shift j) (d+1)
  return a

def generate (c : Chart) (levels : Nat) : ByteArray := Id.run do
  let t := routes o c
  let mut b := (emptyBytes (c.reps.size*c.rows.size)).set! 0 1
  for d in [1:levels+2] do b := layer c t b d.toUInt8
  return b

def descends (c : Chart) (a : ByteArray) (cap h off : Nat) (e : Route c) (j : Nat) : Bool :=
  let d := dist a (off+j)
  decide (d ≤ cap) && ((h == 0 && c.rows[j]! == 0) ||
    decide (dist a (off+atV e.plus j) < d) ||
    decide (dist a (off+atV e.minus j) < d) ||
    e.targets.any fun t => decide (dist a (t.off + atV t.shift j) < d))

def valid (c : Chart) (a : ByteArray) (cap : Nat) : Bool :=
  let t := turns o c
  let u := shifts c k
  chartOK o c && Slices.all (fun i =>
    let h := c.reps[i]!
    let s := address c (o.block (o.join h 0))
    s.id == i && s.mask == 0 &&
      all (descends c a cap h (i*c.rows.size) (route o c t u h)) c.rows.size) 0 c.reps.size 3

end UnitriangularModularDiameter.Exact.Frames
