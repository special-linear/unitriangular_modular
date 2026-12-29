module

/-! # A sign-reduced chart for length estimates in size six

The modulus is q + 1. In the subgroup with trivial last column,
keep a four-by-four block and a four-entry row. Reduce the block by
diagonal signs, carrying the row along, and allow an overall negation
of the row. The verification checks the two parts independently. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

abbrev R (q : Nat) := Fin (q+1)
abbrev Color := Fin 5
abbrev Step := Color × Bool
abbrev Path := List Step

variable {q : Nat}

def width (q : Nat) := (q+1)^4
def count (q : Nat) := (q+1)^5
def blocks (q : Nat) := (q+1)^6

structure E (q : Nat) where
  a01 : R q
  a02 : R q
  a12 : R q
  a03 : R q
  a13 : R q
  a23 : R q
  a04 : R q
  a14 : R q
  a24 : R q
  a34 : R q
  a05 : R q
  a15 : R q
  a25 : R q
  a35 : R q
  a45 : R q
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

def zero : E q := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩


@[inline] def pushDigit (x : R q) (y : Nat) := x.val + (q+1)*y

@[inline] def head (i : Nat) : R q := ⟨i % (q+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

@[inline] def dropDigit (q i : Nat) := i / (q+1)

@[inline] def row (b : E q) : Nat :=
  pushDigit b.a01 (pushDigit b.a02 (pushDigit b.a03 (pushDigit b.a04 (0))))

@[inline] def block (b : E q) : Nat :=
  pushDigit b.a12 (pushDigit b.a13 (pushDigit b.a23 (pushDigit b.a14 (pushDigit b.a24 (pushDigit b.a34 (0))))))

@[inline] def col (b : E q) : Nat :=
  pushDigit b.a05 (pushDigit b.a15 (pushDigit b.a25 (pushDigit b.a35 (pushDigit b.a45 (0)))))

/-- Four digits after deleting the corner. -/
@[inline] def suffix (b : E q) : Nat :=
  pushDigit b.a15 (pushDigit b.a25 (pushDigit b.a35 (pushDigit b.a45 (0))))

@[inline] def join (q h r : Nat) : E q :=
  {zero with
    a01 := head (q := q) (r)
    a02 := head (q := q) (dropDigit q (r))
    a03 := head (q := q) (dropDigit q (dropDigit q (r)))
    a04 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (r))))
    a12 := head (q := q) (h)
    a13 := head (q := q) (dropDigit q (h))
    a23 := head (q := q) (dropDigit q (dropDigit q (h)))
    a14 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (h))))
    a24 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h)))))
    a34 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (dropDigit q (h))))))}

def column (q v : Nat) : E q :=
  {zero with
    a05 := head (q := q) (v)
    a15 := head (q := q) (dropDigit q (v))
    a25 := head (q := q) (dropDigit q (dropDigit q (v)))
    a35 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (v))))
    a45 := head (q := q) (dropDigit q (dropDigit q (dropDigit q (dropDigit q (v)))))}

def read (q k : Nat) : E q :=
  ⟨head (k / (q+1)^0),
   head (k / (q+1)^1),
   head (k / (q+1)^2),
   head (k / (q+1)^3),
   head (k / (q+1)^4),
   head (k / (q+1)^5),
   head (k / (q+1)^6),
   head (k / (q+1)^7),
   head (k / (q+1)^8),
   head (k / (q+1)^9),
   head (k / (q+1)^10),
   head (k / (q+1)^11),
   head (k / (q+1)^12),
   head (k / (q+1)^13),
   head (k / (q+1)^14)⟩

def normal (q v : Nat) : Nat :=
  let b := column q v
  let f (x : R q) := if x.val ≤ (q+1)/2 then x else -x
  col {b with
    a05 := f b.a05, a15 := f b.a15, a25 := f b.a25, a35 := f b.a35, a45 := f b.a45}

def mul (b c : E q) : E q :=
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

def mirror (b : E q) : E q :=
  ⟨b.a45, b.a35, b.a34, b.a25, b.a24,
   b.a23, b.a15, b.a14, b.a13, b.a12,
   b.a05, b.a04, b.a03, b.a02, b.a01⟩

/-- Solve one triangular system for each column of the inverse. -/
def inv (b : E q) : E q :=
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

def sign (neg : Bool) : R q := if neg then -1 else 1

def left (b : E q) (s : R q) : Color → E q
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

def move (b : E q) (t : Step) : E q := left b (sign t.2) t.1

def run (q : Nat) (w : Path) : E q := w.foldl move zero

def reverse (w : Path) : Path := w.reverse.map fun t => (t.1,!t.2)

def steps : Path :=
  (List.finRange 5).flatMap fun i => [(i,false),(i,true)]

/-- Independent signs on the first five coordinates, with the sixth fixed. -/
def flip (k : Nat) (g : E q) : E q :=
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


def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && every p k

/-- Proofs use only the extensional result of each task. -/
def parallel (p : Nat → Bool) (start n : Nat) : Nat → Bool
  | 0 => every (fun i => p (start+i)) n
  | d+1 =>
    let half := n/2
    let a := Task.spawn fun _ => parallel p start half d
    let b := parallel p (start+half) (n-half) d
    b && a.get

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

def orientBlock (q h k : Nat) := block (flip (2*k) (join q h 0))
def orientRow (q r k : Nat) := row (flip (2*k) (join q 0 r))

def chart (q : Nat) : Chart := Id.run do
  let mut reps := #[]
  let mut map : Array Address := Array.emptyWithCapacity (blocks q)
  for h in [0:blocks q] do
    let mut lo := h
    let mut mask := 0
    for s in [1:8] do
      let g := orientBlock q h s
      if g < lo then
        lo := g
        mask := s
    if lo == h then
      map := map.push ⟨reps.size,0⟩
      reps := reps.push h
    else map := map.push ⟨map[lo]!.id,mask⟩
  let mut rows := #[]
  let mut ix := Array.replicate (width q) 0
  for r in [0:width q] do
    let t := orientRow q r 15
    if r ≤ t then
      ix := (ix.set! t rows.size).set! r rows.size
      rows := rows.push r
  let ranks := Array.ofFn (n := 8) fun k =>
    Array.ofFn (n := width q) fun r => ix[orientRow q r.val k.val]!
  return ⟨reps,rows,map,ranks⟩

@[inline] def address (c : Chart) (h : Nat) := c.map[h]!
@[inline] def rank (c : Chart) (s r : Nat) := c.ranks[s]![r]!
@[inline] def atRow (c : Chart) (a : Address) (r : Nat) :=
  a.id*c.rows.size + rank c a.mask r
@[inline] def index (c : Chart) (h r : Nat) := atRow c (address c h) r

def checkBlock (q : Nat) (c : Chart) (h : Nat) : Bool :=
  let a := address c h
  decide (a.id < c.reps.size) && decide (a.mask < 8) &&
    orientBlock q h a.mask == c.reps[a.id]!

def checkRow (q : Nat) (c : Chart) (s r : Nat) : Bool :=
  let i := rank c s r
  let b := join q 0 r
  decide (i < c.rows.size) &&
    (row (flip (2*s) b) == c.rows[i]! || row (flip (2*s+1) b) == c.rows[i]!)

def chartOK (q : Nat) (c : Chart) : Bool :=
  every (checkBlock q c) (blocks q) &&
    every (fun s => every (checkRow q c s) (width q)) 8

/-! ## Building the label array

Only the local descent proof uses these labels. A slot stores one
plus the label. Zero during construction marks an unvisited slot. -/

@[inline] def visit (a : ByteArray) (i : Nat) (d : UInt8) : ByteArray :=
  if a[i]! == 0 then a.set! i d else a

structure Route where
  targets : Array (Nat × Array Nat)
  symmetries : Array (Array Nat)
  plus : Array Nat
  minus : Array Nat
  deriving Inhabited

def routes (q : Nat) (c : Chart) : Array Route := Id.run do
  let tables := Array.ofFn (n := (q+1)^3) fun i =>
    let g := join q (i.val%(q+1)^2+(q+1)^3*(i.val/(q+1)^2)) 0
    let rowNext (s : R q) := c.rows.map fun r =>
      let a := join q 0 r
      let g := {g with a01 := a.a01, a02 := a.a02, a03 := a.a03, a04 := a.a04}
      rank c 0 (row (left g s 0))
    (rowNext 1,rowNext (-1))
  let jumps := c.ranks.map fun a => c.rows.map fun r => a[r]!
  return c.reps.map fun h =>
    let g := join q h 0
    let sym := ((List.range 8).drop 1).filter (fun s => orientBlock q h s == h)
    let cols := (steps.filter fun i => i.1 != 0 && i.1 != 4).map fun t =>
      let a := address c (block (move g t))
      (a.id*c.rows.size,jumps[a.mask]!)
    let w := tables[h%(q+1)^2 + (q+1)^2*(h/(q+1)^3%(q+1))]!
    ⟨cols.toArray,(sym.map fun s => jumps[s]!).toArray,w.1,w.2⟩

def layer (c : Chart) (t : Array Route) (dist : ByteArray) (d : UInt8) : ByteArray := Id.run do
  let mut a := dist
  for i in [0:c.reps.size] do
    let r := t[i]!
    let z := i*c.rows.size
    if !r.symmetries.isEmpty then
      for j in [0:c.rows.size] do
        if a[z+j]! == d then
          for m in r.symmetries do a := a.set! (z+m[j]!) d
    for j in [0:c.rows.size] do
      if a[z+j]! == d then
        a := visit a (z+r.plus[j]!) (d+1)
        a := visit a (z+r.minus[j]!) (d+1)
        for t in r.targets do a := visit a (t.1+t.2[j]!) (d+1)
  return a

def emptyBytes (n : Nat) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push 0
  return a

def generate (q : Nat) (c : Chart) (levels : Nat) : ByteArray := Id.run do
  let t := routes q c
  let mut b := (emptyBytes (c.reps.size*c.rows.size)).set! 0 1
  for d in [1:levels+2] do b := layer c t b d.toUInt8
  return b

@[inline] def dist (a : ByteArray) (i : Nat) := a[i]!.toNat - 1
@[inline] def estimate (c : Chart) (a : ByteArray) (b : E q) :=
  dist a (index c (block b) (row b))

@[inline] def down (c : Chart) (a : ByteArray) (b : E q) (d : Nat) (i : Color) : Bool :=
  decide (estimate c a (left b 1 i) < d) ||
  decide (estimate c a (left b (-1) i) < d)

def descends (q : Nat) (c : Chart) (a : ByteArray) (cap i j : Nat) : Bool :=
  let b := join q c.reps[i]! c.rows[j]!
  let d := dist a (i*c.rows.size+j)
  decide (d ≤ cap) && ((block b == 0 && row b == 0) ||
    down c a b d 0 || down c a b d 1 || down c a b d 2 || down c a b d 3)

def valid (q : Nat) (c : Chart) (a : ByteArray) (cap : Nat) : Bool :=
  chartOK q c &&
  parallel (fun i => every (descends q c a cap i) c.rows.size) 0 c.reps.size 2

end UnitriangularModularDiameter.Exact.FoldedSix
