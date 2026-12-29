module

public import SixBatches

/-! # Combining the row and corner masks before scanning

The inverse corner depends only on the chosen lift and a row of the
residual. Its allowed values depend only on the lift and the inner block.
Cache one intersection for each different set of allowed values. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Sieve

set_option autoImplicit false

variable {q : Nat}

def movesDown (q h : Nat) : Mask :=
  packMask (fun s => decide (orientBlock q h s < h)) 0 16 0

def free (p : Lift q) : Mask :=
  packMask (fun s => col (flip (2*s) p.build) == col p.build) 0 16 0

/-- Sign changes which preserve the chosen column can also reduce the
inner block of the inverse. If the first sign is free it reduces the row. -/
def firstSign (p : Lift q) (r : Nat) : Bool :=
  let h := mul (join q 0 r) (inv p.build)
  col (flip 1 p.build) != col p.build || decide (row h ≤ row (flip 1 h))

def firstMasks (x : Choice q) : Vector Mask (chunks q) :=
  Vector.ofFn fun j => atN x.mask j.val &&& packMask (firstSign x.p) (64*j.val) 64 0

abbrev Masks (q : Nat) := Vector Mask (chunks q)

def maskRows (x : Choice q) (f : Masks q) (g : Mask) : Masks q :=
  Vector.ofFn fun j =>
    let b := atN f j.val
    if b == 0 then 0 else
    b &&& packMask (fun r => decide (r < width q) &&
      (g &&& ((1 : Mask) <<< (atN x.z r).toUInt64)) != 0) (64*j.val) 64 0

structure Gate (q : Nat) where
  allowed : Mask
  rows : Masks q
  deriving Inhabited

def cache (x : Choice q) : Vector (Gate q) (width q) :=
  let f := maskRows x (firstMasks x)
  let v := x.gate.toList.eraseDups.map (fun g => (g,Gate.mk g (f g)))
  Vector.ofFn fun i =>
    let g := atN x.gate i.val
    match v.find? (fun p => p.1 == g) with
    | some p => p.2
    | none => ⟨g,f g⟩

structure Selectors (q : Nat) where
  p : Lift q
  backwards : E q
  sym : Mask
  gates : Vector (Gate q) (width q)
  forward : Vector Bool (width q)
  a : Alternate q
  b : Alternate q
  deriving Inhabited

def compile (x : Choice q) : Selectors q :=
  ⟨x.p, inv x.p.build, free x.p, cache x, x.forward, x.alt1, x.alt2⟩

/-- Matrix entries needed at the level of an entire block. -/
@[inline] def core (b u : E q) : Nat :=
  pushDigit (b.a12 + u.a12) (pushDigit (b.a13 + u.a13 + b.a12*u.a23)
    (pushDigit (b.a23 + u.a23) (pushDigit (b.a14 + u.a14 + b.a12*u.a24 + b.a13*u.a34)
    (pushDigit (b.a24 + u.a24 + b.a23*u.a34) (pushDigit (b.a34+u.a34) 0)))))

@[inline] def last (b u : E q) : Nat :=
  pushDigit (u.a15 + b.a12*u.a25 + b.a13*u.a35 + b.a14*u.a45)
    (pushDigit (u.a25 + b.a23*u.a35 + b.a24*u.a45)
    (pushDigit (u.a35 + b.a34*u.a45) (pushDigit u.a45 0)))

@[inline] def turn (p u : E q) : Nat :=
  pushDigit (p.a01 + u.a01) (pushDigit (p.a02 + u.a02 + p.a01*u.a12)
    (pushDigit (p.a03 + u.a03 + p.a01*u.a13 + p.a02*u.a23)
    (pushDigit (p.a04 + u.a04 + p.a01*u.a14 + p.a02*u.a24 + p.a03*u.a34) 0)))

/-- A threshold in the sign-reduced chart. A negative answer excludes
the entire orbit of the inner block. -/
def reaches (a : ByteArray) (k off : Nat) : Nat → Bool
  | 0 => false
  | n+1 => decide (k ≤ dist a (off+n)) || reaches a k off n

def possible (c : Chart) (a : ByteArray) (k : Nat) :=
  Vector.ofFn (n := c.reps.size) fun i => reaches a k (i.val*c.rows.size) c.rows.size

def above (a : ByteArray) (k off : Nat) (rs : Array Nat)
    (size start : Nat) : Nat → Mask → Mask
  | 0, acc => acc
  | n+1, acc =>
    let r := start+n
    let take := decide (r < size) && decide (k ≤ dist a (off+rs[r]!))
    above a k off rs size start n ((acc <<< 1) ||| (if take then 1 else 0))

def parityMask (q target t h : Nat) : Mask :=
  if (q+1)%2 == 1 then 0xffffffffffffffff
  else if (shade (join q h 0) + t)%2 == target%2 then 0x5555555555555555
  else 0xaaaaaaaaaaaaaaaa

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

structure FixedBlock (q : Nat) where
  direction : Nat
  rows : Masks q
  first : Address
  second : Address

@[inline] def rowOK (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t h : Nat) (add : Adds) (rows : Vector Nat (width q))
    (x : Selectors q) (b : FixedBlock q) (r : Nat) : Bool :=
  !(atN x.forward (plus q add b.direction (atN rows r))) ||
    cheap c a x.a b.first (target-t) r || cheap c a x.b b.second (target-t) r ||
    tryFull ps c a keys target (mul x.p.build (inv (join q h r)))

def walk (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t h : Nat) (add : Adds) (rows : Vector Nat (width q))
    (x : Selectors q) (b : FixedBlock q) (start : Nat) : Nat → Mask → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 ||
    (let i := select z
     rowOK ps c a keys target t h add rows x b (start+i) &&
       walk ps c a keys target t h add rows x b start n (z &&& ~~~((1 : Mask) <<< i.toUInt64)))

def sift (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t h : Nat) (add : Adds) (rows : Vector Nat (width q)) (js : List Chunk)
    (middle back : E q) (down : Vector Mask (blocks q)) (x : Selectors q) : Bool :=
  let g := atN x.gates (last middle x.backwards)
  g.allowed == 0 || (x.sym &&& atN down (core middle x.backwards)) != 0 ||
    (let b : FixedBlock q := ⟨turn x.p.build back, g.rows,
       address c (core middle x.a.delta), address c (core middle x.b.delta)⟩
     js.all fun j =>
       let z := j.bits &&& atN b.rows (j.start/64)
       z == 0 || walk ps c a keys target t h add rows x b j.start 64 z)

def inspect (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t : Nat) (add : Adds) (xs : List (Selectors q))
    (activeBlock : Vector Bool c.reps.size) (down : Vector Mask (blocks q)) (h : Nat) : Bool :=
  !(atN activeBlock (address c h).id) ||
    (let js := active q c a target t h
     js.isEmpty ||
       (let rows := Vector.ofFn (n := width q) fun r => inverseRow q h r.val
        let b := join q h 0
        xs.all (sift ps c a keys target t h add rows js b (inv b) down)))

/-- Spread inner blocks of comparable difficulty among workers. -/
def permute (q i : Nat) := (101119*i) % blocks q

def permutes (q undo : Nat) :=
  every (fun h => permute q (undo*h % blocks q) == h) (blocks q)

def portion (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (down : Vector Mask (blocks q)) (target radius split t : Nat) : Bool :=
  let rad := radii q radius
  let xs := (candidates ps t).map (prepare ps rad)
  xs.all ready &&
    (let f := inspect ps c a keys target t (adds q) (xs.map compile) (possible c a (target-t)) down
     Slices.all (fun i => f (permute q i)) 0 (blocks q) split)

def check (q cap target radius split undo : Nat) (keys ts : List Nat) : Bool :=
  let c := chart q
  let a := generate q c cap
  let ps := plans q radius
  let down := Vector.ofFn (n := blocks q) fun h => movesDown q h.val
  every (good ps radius) (count q) && permutes q undo &&
    ts.all (portion ps c a keys down target radius split)

end UnitriangularModularDiameter.Exact.FoldedSix.Sieve
