module

public import FoldedSix
public import Slices

/-! # Screening column lifts in size six

Enumerate the inverse residual in the sign-reduced chart. For each
fixed inner block, a bit set records possible rows. The first row of
the inverse product depends only on the chosen lift and that row.
The lower part of its last column depends only on the inner block.
Intersect the two conditions before constructing full candidates. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

variable {q : Nat}

def next (q v : Nat) (t : Step) : Nat := col (move (column q v) t)

def radii (q radius : Nat) : ByteArray := Id.run do
  let mut a := (emptyBytes (count q)).set! 0 1
  for d in [1:radius+1] do
    for v in [0:count q] do
      if a[v]! == d.toUInt8 then
        for t in steps do a := visit a (next q v t) (d+1).toUInt8
  return a

def path (q : Nat) (a : ByteArray) (order : Path) (v : Nat) : Nat → Path
  | 0 => []
  | n+1 =>
    match order.find? (fun t => a[next q v t]! < a[v]!) with
    | none => []
    | some t => t :: path q a order (next q v t) n

structure Lift (q : Nat) where
  first : Path
  last : Path
  build : E q
  clear : E q
  other : E q
  score : Nat
  deriving Inhabited

def plan (q : Nat) (a : ByteArray) (radius v : Nat) : Lift q :=
  let w := path q a steps v radius
  let u := path q a steps.reverse v radius
  ⟨w,u,run q (reverse w),run q w,run q u,w.length * count q + normal q v⟩

abbrev Plans (q : Nat) := Vector (Lift q) (count q)

def plans (q radius : Nat) : Plans q :=
  let a := radii q radius
  Vector.ofFn fun i => plan q a radius i.val

@[inline] def get (ps : Plans q) (v : Nat) := ps[v % count q]'(Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _)))

def good (ps : Plans q) (radius v : Nat) : Bool :=
  let p := get ps v
  let u := normal q v
  col p.build == v && decide (p.first.length ≤ radius) &&
    ((q+1)%2 == 1 || (p.build.a01+p.build.a12+p.build.a23+p.build.a34+p.build.a45).val%2 == p.first.length%2) &&
    p.score == (get ps u).score && normal q u == u &&
    (List.range 32).any fun s => col (flip s (column q v)) == u

def short (ps : Plans q) (c : Chart) (a : ByteArray) (g : E q) (budget t : Nat) : Bool :=
  let p := get ps (col g)
  decide (p.first.length < t) ||
    (let r := mul p.clear g
     col r == 0 && decide (estimate c a r + p.first.length ≤ budget)) ||
    (let r := mul p.other g
     col r == 0 && decide (estimate c a r + p.last.length ≤ budget))

def test (ps : Plans q) (c : Chart) (a : ByteArray) (g : E q) (budget t : Nat) : Bool :=
  short ps c a (mirror g) budget t ||
    (let h := inv g
     short ps c a h budget t || short ps c a (mirror h) budget t) || short ps c a g budget t

def solves (ps : Plans q) (c : Chart) (a : ByteArray) (g : E q) (budget : Nat) : Nat → Bool
  | 0 => test ps c a g budget 0
  | depth+1 => test ps c a g budget 0 ||
    (decide (0 < budget) &&
      (steps.any (fun i => solves ps c a (move g i) (budget-1) depth) ||
        steps.any (fun i => solves ps c a (move (mirror g) i) (budget-1) depth)))

def exceptional (keys : List Nat) (g : E q) : Bool :=
  keys.any fun k => (List.range 32).any fun s =>
    let b := flip s (read q k)
    g == b || g == mirror b || g == inv b || g == mirror (inv b)

/-! ## Sets of rows -/

abbrev Mask := UInt64

def packMask (p : Nat → Bool) (start : Nat) : Nat → Mask → Mask
  | 0, acc => acc
  | n+1, acc =>
    packMask p start n ((acc <<< 1) ||| (if p (start+n) then 1 else 0))

/-- The selected bit is explicitly removed from the mask. Only an
empty remainder counts as success, independently of the bit selector. -/
def bitIndex : ByteArray := Id.run do
  let mut a := emptyBytes 64
  for i in [0:64] do
    let j := (((1 : UInt64) <<< i.toUInt64) * 0x03f79d71b4cb0a89) >>> 58
    a := a.set! j.toNat i.toUInt8
  return a

@[inline] def select (z : Mask) : Nat :=
  bitIndex[(((z &&& (0-z)) * 0x03f79d71b4cb0a89) >>> 58).toNat]!.toNat

def chunks (q : Nat) := (width q + 63) / 64

structure Chunk where
  start : Nat
  bits : Mask
  deriving Inhabited

def shade (b : E q) : Nat := (b.a01+b.a12+b.a23+b.a34+b.a45).val % 2

@[inline] def eligible (q : Nat) (c : Chart) (a : ByteArray) (target t h r : Nat) : Bool :=
  let d := dist a (index c h r)
  decide (target ≤ d+t) && ((q+1)%2 == 1 || (shade (join q h r) + t) % 2 == target % 2)

def rowBits (q : Nat) (c : Chart) (a : ByteArray) (target t h start : Nat) : Nat → Mask → Mask
  | 0, acc => acc
  | n+1, acc =>
    let r := start+n
    let take := decide (r < width q) && eligible q c a target t h r
    rowBits q c a target t h start n ((acc <<< 1) ||| (if take then 1 else 0))

def batch (q : Nat) (c : Chart) (a : ByteArray) (target t h j : Nat) : Chunk :=
  let start := 64*j
  ⟨start,rowBits q c a target t h start 64 0⟩

def activeRows (q : Nat) (c : Chart) (a : ByteArray) (target t h : Nat) :=
  ((List.range (chunks q)).map (batch q c a target t h)).filter
    (fun z => z.bits != 0)

/-! ## Independent restrictions on rows and columns -/

def before (ps : Plans q) (p : Lift q) (r : Nat) : Bool :=
  let y := mul (join q 0 r) (inv p.build)
  decide (p.score ≤ (get ps (col (mirror y))).score)

def after (ps : Plans q) (p : Lift q) (r : Nat) : Bool :=
  let b := join q 0 r
  decide (p.score ≤ (get ps (col (mirror {b with a05 := p.build.a05}))).score)

def corner (p : Lift q) (r : Nat) : R q :=
  (mul (join q 0 r) (inv p.build)).a05

def allowed (ps : Plans q) (p : Lift q) (u : Nat) (x : R q) : Bool :=
  decide (p.score ≤ (get ps (pushDigit x u)).score)

def tail (p : Lift q) (h : Nat) : Nat :=
  suffix (mul (join q h 0) (inv p.build))

def inverseRow (q h r : Nat) :=
  let b := join q h r
  let x := -b.a01
  let y := -b.a02 - x*b.a12
  let z := -b.a03 - x*b.a13 - y*b.a23
  let t := -b.a04 - x*b.a14 - y*b.a24 - z*b.a34
  pushDigit x (pushDigit y (pushDigit z (pushDigit t 0)))

def shift (p : Lift q) (h : Nat) : Nat :=
  row (mul p.build (inv (join q h 0)))

def sum2 (q x y : Nat) : Nat :=
  let m := q+1
  ((x%m + y%m)%m) + m*((x/m + y/m)%m)

abbrev Adds := Array (Array Nat)

def adds (q : Nat) : Adds :=
  Array.ofFn (n := (q+1)^2) fun i =>
  Array.ofFn (n := (q+1)^2) fun j => sum2 q i.val j.val

@[inline] def plus (q : Nat) (t : Adds) (x y : Nat) : Nat :=
  let m := (q+1)^2
  t[x%m]![y%m]! + m*t[x/m]![y/m]!

/-- A second lift multiplies the inverse residual on the right by a
fixed zero-column matrix. Its effect on the row is independent of the block. -/
def change (p : Lift q) (w : Path) := mul (inv p.build) (run q (reverse w))

def movedRow (u : E q) (r : Nat) := row (mul (join q 0 r) u)
def movedBlock (u : E q) (h : Nat) := block (mul (join q h 0) u)

/-- Indexing by a bounded natural, with reduction for all other inputs. -/
@[inline] def atN {n : Nat} {α : Type} [Inhabited α] (v : Vector α n) (i : Nat) : α :=
  v.toArray[i]!

def trial (q : Nat) (a : ByteArray) (v seed : Nat) : Nat → Path
  | 0 => []
  | n+1 =>
    let opts := steps.filter fun t => a[next q v t]! < a[v]!
    if h : opts.length = 0 then []
    else
      let t := opts[seed % opts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))
      t :: trial q a (next q v t) ((seed*16807+17)%2147483647) n

def spread (b : E q) :=
  let wt (x : R q) := min x.val (q+1-x.val)
  wt b.a01 + wt b.a02 + wt b.a03 + wt b.a04 +
    3*(wt b.a12+wt b.a13+wt b.a14+wt b.a23+wt b.a24+wt b.a34)

def diverse (p : Lift q) (u : E q) (w : Path) :=
  let b := change p w
  min (spread b) (spread (mul (inv u) b))

def choose (p : Lift q) (u : E q) (ws : List Path) : Path :=
  ws.foldl (fun best w => if diverse p u best < diverse p u w then w else best) p.last

structure Alternate (q : Nat) where
  word : Path
  delta : E q
  effect : Vector Nat (width q)
  deriving Inhabited

def alternative (p : Lift q) (w : Path) : Alternate q :=
  let u := change p w
  ⟨w,u,Vector.ofFn fun r => movedRow u r.val⟩

structure Choice (q : Nat) where
  p : Lift q
  mask : Vector Mask (chunks q)
  gate : Vector Mask (width q)
  z : Vector Nat (width q)
  forward : Vector Bool (width q)
  alt1 : Alternate q
  alt2 : Alternate q
  deriving Inhabited

def prepare (ps : Plans q) (rad : ByteArray) (v : Nat) : Choice q :=
  let p := get ps v
  let ws := (List.range 32).map fun i => trial q rad v ((i+1)*101119) p.first.length
  let a := alternative p (choose p zero ws)
  let b := alternative p (choose p a.delta ws)
  ⟨p,Vector.ofFn (fun j => packMask (before ps p) (64*j.val) 64 0),
    Vector.ofFn (fun u => packMask (fun i => allowed ps p u.val (head i)) 0 (q+1) 0),
    Vector.ofFn (fun r => (corner p r.val).val), Vector.ofFn (fun r => after ps p r.val),a,b⟩

def goodAlt (p : Lift q) (a : Alternate q) : Bool :=
  a.delta == change p a.word && col a.delta == 0 && decide (a.word.length ≤ p.first.length)

def ready (x : Choice q) : Bool := goodAlt x.p x.alt1 && goodAlt x.p x.alt2

structure Fixed where
  rotated : Nat
  allowed : Mask
  first : Address
  second : Address
  deriving Inhabited

def fixBlock (c : Chart) (x : Choice q) (h : Nat) : Fixed :=
  ⟨shift x.p h, atN x.gate (tail x.p h), address c (movedBlock x.alt1.delta h),
    address c (movedBlock x.alt2.delta h)⟩

@[inline] def cheap (c : Chart) (a : ByteArray) (x : Alternate q)
    (b : Address) (bound r : Nat) : Bool :=
  decide (dist a (atRow c b (atN x.effect r)) < bound)

def tryFull (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target : Nat) (y : E q) : Bool :=
  let budget := target - 1
  solves ps c a y budget 1 || solves ps c a y budget 2 ||
    exceptional keys y || solves ps c a y budget 3 || solves ps c a y budget 5

@[inline] def rowTest (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t h : Nat) (add : Adds) (rows : Vector Nat (width q))
    (x : Choice q) (b : Fixed) (r : Nat) : Bool :=
  (b.allowed &&& ((1 : Mask) <<< (atN x.z r).toUInt64)) == 0 ||
    !(atN x.forward (plus q add b.rotated (atN rows r))) ||
    cheap c a x.alt1 b.first (target-t) r ||
    cheap c a x.alt2 b.second (target-t) r ||
    tryFull ps c a keys target (mul x.p.build (inv (join q h r)))

def scan (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t h : Nat) (add : Adds) (rows : Vector Nat (width q))
    (x : Choice q) (b : Fixed) (start : Nat) : Nat → Mask → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 ||
    (let i := select z
     rowTest ps c a keys target t h add rows x b (start+i) &&
       scan ps c a keys target t h add rows x b start n (z &&& ~~~((1 : Mask) <<< i.toUInt64)))

def process (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t h : Nat) (add : Adds) (rows : Vector Nat (width q))
    (active : List Chunk) (x : Choice q) : Bool :=
  let b := fixBlock c x h
  b.allowed == 0 || active.all fun j =>
    let v := j.bits &&& atN x.mask (j.start/64)
    v == 0 || scan ps c a keys target t h add rows x b j.start 64 v

def byBlock (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target t : Nat) (add : Adds) (xs : List (Choice q)) (h : Nat) : Bool :=
  let active := activeRows q c a target t h
  active.isEmpty ||
    (let rows := Vector.ofFn (n := width q) fun r => inverseRow q h r.val
     xs.all (process ps c a keys target t h add rows active))

def candidates (ps : Plans q) (t : Nat) : List Nat :=
  (List.range (count q)).filter fun v =>
    normal q v == v && (get ps v).first.length == t

def band (ps : Plans q) (c : Chart) (a : ByteArray) (keys : List Nat)
    (target radius split t : Nat) : Bool :=
  let rad := radii q radius
  let xs := (candidates ps t).map (prepare ps rad)
  xs.all ready && Slices.all (byBlock ps c a keys target t (adds q) xs) 0 (blocks q) split

def check (q cap target radius split : Nat) (keys ts : List Nat) : Bool :=
  let c := chart q
  let a := generate q c cap
  let ps := plans q radius
  every (good ps radius) (count q) &&
    ts.all (band ps c a keys target radius split)

end UnitriangularModularDiameter.Exact.FoldedSix
