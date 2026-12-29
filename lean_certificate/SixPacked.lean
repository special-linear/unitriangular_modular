module

public import SixDirect

/-! # Compact distance and orbit tests for groups with six rows

Two upper estimates fit in a byte. A lookup table supplies proposed
representatives, which are always compared with the matrix itself.
Partitioning the column list bounds memory use independently of the
number of candidates of a given cost. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

open Sieve Direct

variable {q : Nat}

/-- Saturate the small distances at eleven. -/
def compact (a : ByteArray) : ByteArray := Id.run do
  let n := (a.size+1)/2
  let mut z := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    let j := i+i
    let b := dist a j - 11
    let c := if j+1 < a.size then dist a (j+1) - 11 else 0
    z := z.push (b + 16*c).toUInt8
  return z

@[inline] def upper (z : ByteArray) (i : Nat) : Nat :=
  let b := z[i/2]!.toNat
  11 + (if i%2 == 0 then b%16 else b/16)

def coversLabels (a z : ByteArray) : Bool :=
  Slices.all (fun i => decide (dist a i ≤ upper z i)) 0 a.size 3

/-- Each bucket contains indices in the list of words and sign choices.
A collision merely adds comparisons. -/
structure Directory where
  keys : Array Nat
  bins : Array (List (Nat × Nat))

def bin (g : E q) : Nat :=
  (block g * 65537 + row g * 1031 + col g * 257) % 524287

def directory (q : Nat) (keys : List Nat) : Directory := Id.run do
  let ks := keys.toArray
  let mut a : Array (List (Nat × Nat)) := Array.replicate 524287 []
  for i in [0:ks.size] do
    let x := read q ks[i]!
    for s in [0:32] do
      let g := flip s x
      let h := inv g
      for b in [g,mirror g,h,mirror h] do
        a := a.modify (bin b) ((i,s) :: ·)
  return ⟨ks,a⟩

def listed (ks : Directory) (g : E q) : Bool :=
  ks.bins[bin g]!.any fun u =>
    if h : u.1 < ks.keys.size then
      let b := flip u.2 (read q ks.keys[u.1])
      decide (u.2 < 32) && (g == b || g == mirror b || g == inv b || g == mirror (inv b))
    else false

@[inline] def price (c : Chart) (a : ByteArray) (u g : E q) :=
  upper a (index c (coreOf u g) (rowOf u g))

@[inline] def fast (ps : Plans q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) :=
  let p := atN ps (col g)
  decide (price c a p.clear g + p.first.length ≤ budget) ||
    decide (price c a p.other g + p.last.length ≤ budget)

def quick (ps : Plans q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) : Bool :=
  fast ps c a budget (mirror g) ||
    (let z := inv g
     fast ps c a budget z || fast ps c a budget (mirror z)) ||
    fast ps c a budget g


def reduce (ps : Plans q) (c : Chart) (a : ByteArray) (budget : Nat) (g : E q) : Nat → Bool
  | 0 => quick ps c a budget g
  | depth+1 => quick ps c a budget g ||
    (decide (0 < budget) &&
      (steps.any (fun i => reduce ps c a (budget-1) (move g i) depth) ||
       steps.any (fun i => reduce ps c a (budget-1) (move (mirror g) i) depth)))

def signedTest (ps : Plans q) (c : Chart) (a : ByteArray) (budget depth : Nat) (g : E q) :=
  (List.range 32).any fun s => reduce ps c a budget (flip s g) depth

def finish (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target : Nat) (g : E q) :=
  reduce ps c a (target-1) g 1 || listed keys g || reduce ps c a (target-1) g 2 ||
    reduce ps c a (target-1) g 3 || signedTest ps c a (target-1) 3 g ||
    signedTest ps c a (target-1) 4 g || reduce ps c a (target-1) g 5

def reaches (a : ByteArray) (k off : Nat) : Nat → Bool
  | 0 => false
  | n+1 => decide (k ≤ upper a (off+n)) || reaches a k off n

def possible (c : Chart) (a : ByteArray) (k : Nat) :=
  Vector.ofFn (n := c.reps.size) fun i => reaches a k (i.val*c.rows.size) c.rows.size

def above (a : ByteArray) (k off : Nat) (rs : Array Nat)
    (size start : Nat) : Nat → Mask → Mask
  | 0, acc => acc
  | n+1, acc =>
    let r := start+n
    let take := decide (r < size) && decide (k ≤ upper a (off+rs[r]!))
    above a k off rs size start n ((acc <<< 1) ||| (if take then 1 else 0))


def piece (a : ByteArray) (k off : Nat) (rs : Array Nat) (size : Nat)
    (parity : Mask) (j : Nat) : Chunk :=
  let start := 64*j
  ⟨start,parity &&& above a k off rs size start 64 0⟩

def active (q : Nat) (c : Chart) (a : ByteArray) (target t h : Nat) :=
  let ad := address c h
  let k := target-t
  let off := ad.id*c.rows.size
  let parity := parityMask q target t h
  let rs := c.ranks[ad.mask]!
  ((List.range (chunks q)).map (piece a k off rs (width q) parity)).filter (fun j => j.bits != 0)


@[inline] def cheap (c : Chart) (a : ByteArray) (x : Alternate q)
    (b : Address) (bound r : Nat) : Bool :=
  decide (upper a (atRow c b (atN x.effect r)) < bound)

@[inline] def rowOK (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Selectors q) (b : FixedBlock q) (r : Nat) : Bool :=
  cheap c a x.a b.first (target-t) r ||
    (let v := sumRow q add b.direction (atN rows r)
     !atN x.forward v || cheap c a x.b b.second (target-t) r ||
       finish ps c a keys target (assemble x.p.build back v))

def walk (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (back : E q)
    (x : Selectors q) (b : FixedBlock q) (start : Nat) : Nat → Mask → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 ||
    (let i := select z
     rowOK ps c a keys target t add rows back x b (start+i) &&
       walk ps c a keys target t add rows back x b start n (z &&& ~~~((1 : Mask) <<< i.toUInt64)))

def sift (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (rows : Vector Nat (width q)) (js : List Chunk)
    (middle back : E q) (down : Vector Mask (blocks q)) (x : Selectors q) : Bool :=
  let g := atN x.gates (lastOf middle x.backwards)
  g.allowed == 0 || (x.sym &&& atN down (coreOf middle x.backwards)) != 0 ||
    (let b : FixedBlock q := ⟨rowOf x.p.build back, g.rows,
       address c (coreOf middle x.a.delta), address c (coreOf middle x.b.delta)⟩
     js.all fun j =>
       let z := j.bits &&& atN b.rows (j.start/64)
       z == 0 || walk ps c a keys target t add rows back x b j.start 64 z)

def inspect (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (target t : Nat) (add : Adds) (xs : List (Selectors q))
    (activeBlock : Vector Bool c.reps.size) (down : Vector Mask (blocks q)) (h : Nat) : Bool :=
  !(atN activeBlock (address c h).id) ||
    (let js := active q c a target t h
     js.isEmpty ||
       (let rows := Vector.ofFn (n := width q) fun r => inverseRow q h r.val
        let b := join q h 0
        xs.all (sift ps c a keys target t add rows js b (inv b) down)))


def portion (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (down : Vector Mask (blocks q)) (target radius split t parts j : Nat) : Bool :=
  let rad := radii q radius
  let ys := (candidates ps t).filter fun v => v % parts == j
  let xs := ys.map (build ps rad)
  xs.all Prod.fst &&
    (let f := inspect ps c a keys target t (adds q) (xs.map Prod.snd) (possible c a (target-t)) down
     Slices.all (fun i => f (permute q i)) 0 (blocks q) split)

def batch (ps : Plans q) (c : Chart) (a : ByteArray) (keys : Directory)
    (down : Vector Mask (blocks q)) (target radius split : Nat) (b : Nat × Nat) :=
  decide (0 < b.2) && every (portion ps c a keys down target radius split b.1 b.2) b.2

@[noinline] def verify (q target radius split undo : Nat) (keys : List Nat)
    (ts : List (Nat × Nat)) (c : Chart) (z : ByteArray) : Bool :=
  let ps := plans q radius
  let down := Vector.ofFn (n := blocks q) fun h => movesDown q h.val
  let ks := directory q keys
  every (good ps radius) (count q) && permutes q undo && every (clears ps) (count q) &&
    ts.all (batch ps c z ks down target radius split)

@[noinline] def check (q cap target radius split undo : Nat) (keys : List Nat)
    (ts : List (Nat × Nat)) : Bool :=
  let c := chart q
  let a := generate q c cap
  let z := compact a
  valid q c a cap && coversLabels a z && verify q target radius split undo keys ts c z

/-- Column-major keys for the size-six products at modulus twelve. -/
def keys12 : List Nat :=
  ((include_str "ExactDiameters/certificates/Products.txt").splitOn "\n").filterMap fun line => do
    guard (line.startsWith "6 12 ")
    let _ :: _ :: key :: _ := line.trimAscii.toString.splitOn " " | none
    key.toNat?

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
