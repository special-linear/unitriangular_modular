module

public import Slices

/-! # Double insertion by packed sums of gap contributions

Five unsigned digits per word leave eleven bits per coordinate.
The two operands use opposite orders so the middle digit of a product
is the scalar product. A job stores the two side indices and the set of
corners covered so far. Only unfinished jobs pass to the next group. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

/-- The three side entries and ten pairing coordinates. -/
structure Piece where
  side : UInt64
  lo : UInt64
  hi : UInt64
  deriving BEq, Inhabited

def empty : Piece := ⟨0,0,0⟩

@[inline] def combine (x y : Piece) : Piece :=
  ⟨x.side+y.side,x.lo+y.lo,x.hi+y.hi⟩

/-- Pack five coordinates, least significant digit first. -/
@[inline] def pack (x y z u v : Nat) : UInt64 :=
  (x+2048*(y+2048*(z+2048*(u+2048*v)))).toUInt64

@[inline] def lane (x : UInt64) (shift : UInt64) : Nat :=
  ((x >>> shift) &&& 2047).toNat

@[inline] def reduce (m : Nat) (x : UInt64) : UInt64 :=
  pack (lane x 0 % m) (lane x 11 % m) (lane x 22 % m) (lane x 33 % m) (lane x 44 % m)

@[inline] def sideKey (m : Nat) (v : Piece) : Nat :=
  (lane v.side 22 % m * m + lane v.side 11 % m) * m + lane v.side 0 % m

def size (m : Nat) := (m/2+1)*m*m

/-- A chain is built in decreasing order of cost, then reversed. -/
inductive Chain where
  | nil
  | cons (n cost : Nat) (lo hi : UInt64) (tail : Chain)
  deriving Inhabited

def Chain.rev : Chain → Chain → Chain
  | .nil, a => a
  | .cons n c x y r, a => r.rev (.cons n c x y a)

def Chain.contains (x y : UInt64) : Chain → Bool
  | .nil => false
  | .cons _ _ a b r => (x == a && y == b) || r.contains x y

@[inline] def Chain.length : Chain → Nat
  | .nil => 0
  | .cons n _ _ _ _ => n

abbrev Store := Array Chain

@[inline] def put (m cap cost : Nat) (v : Piece) (a : Store) : Store :=
  let i := sideKey m v
  if h : i < a.size then
    let l := a[i]
    if cap ≤ l.length then a else
    let x := reduce m v.lo
    let y := reduce m v.hi
    if l.contains x y then a else
    a.set i (.cons (l.length+1) cost x y l)
  else a

abbrev Basis := Piece × Piece
abbrev Options := List (Nat × Piece)

def times (v : Piece) : Nat → Piece
  | 0 => empty
  | n+1 => combine (times v n) v

def powers (v : Piece) (k : Nat) : Options :=
  (List.range k).map fun i => (i+1, times v (i+1))

def signed (m : Nat) (u : Basis) : Options :=
  powers u.1 (m/2) ++ powers u.2 ((m-1)/2)

def positive (m : Nat) (u : Basis) : Options :=
  (powers u.1 (m/2)).reverse

/-- A bounded number of distinct contributions per side suffices.
Nothing is inferred from exhausting a search bound. -/
def gather (m cap cost : Nat) : List Options → Nat → Piece → Store → Store
  | [], left, v, a => if left = 0 then put m cap cost v a else a
  | opts::rest, left, v, a =>
    if left = 0 then put m cap cost v a else
    let a := opts.foldl (fun b t =>
      if t.1 ≤ left then gather m cap cost rest (left-t.1) (combine v t.2) b else b) a
    gather m cap cost rest left v a

def layer (m cap cost : Nat) (src : List Basis) (all pos : List Options) (a : Store) : Store :=
  if cost ≥ 8 && (cap == 32 || (m ≥ 18 && cost > 8)) then
    let a := if cost ≤ m/2 then gather m cap cost pos cost empty a else a
    if m ≥ 18 && cost ≤ 9 then
      src.foldl (fun b t => gather m cap cost pos (cost-1) t.2 b) a
    else a
  else gather m cap cost all cost empty a

def records (m cap limit : Nat) (bases : List Basis) : Store :=
  let src := bases.eraseDups
  let all := src.map (signed m)
  let pos := src.map (positive m)
  let a := (List.range (min limit 10 + 1)).foldl
    (fun b k => layer m cap k src all pos b) (Array.replicate (size m) .nil)
  a.map (fun x => x.rev .nil)

structure Source where
  cost : Nat
  left : List Basis
  right : List Basis
  deriving Inhabited

structure Pairing where
  budget : Nat
  rows : Store
  cols : Store
  deriving Inhabited

def table (m pass : Nat) (s : Source) : Pairing :=
  let budget := 4*(m/2)-s.cost
  let limit := if pass ≠ 0 && m == 17 then 8 else max (m/2) ((budget+1)/2)
  let cap := if pass == 0 then 32 else if pass == 2 then 12 else if m == 17 then 65 else 48
  ⟨budget, records m cap limit s.left, records m cap limit s.right⟩

@[inline] def center (a b : UInt64) : UInt64 :=
  ((a * b) >>> 44) &&& 2047

@[inline] def modulo (m : Nat) (z : UInt64) : UInt64 :=
  if m == 17 then z%17 else if m == 18 then z%18 else
  if m == 19 then z%19 else if m == 20 then z%20 else z % m.toUInt64

@[inline] def mark (m : Nat) (x y a b : UInt64) : UInt64 :=
  1 <<< modulo m (center x a + center y b)

def columns (m k : Nat) (full x y : UInt64) : Chain → UInt64 → UInt64
  | .nil, mask => mask
  | .cons _ c a b l, mask =>
    if k < c then mask else
    let z := mask ||| mark m x y a b
    if z == full then z else columns m k full x y l z

def rows (m k : Nat) (full : UInt64) (right : Chain) : Chain → UInt64 → UInt64
  | .nil, mask => mask
  | .cons _ c x y l, mask =>
    if k < c then mask else
    let z := columns m (k-c) full x y right mask
    if z == full then z else rows m k full right l z

def applyTables (m i j : Nat) (full : UInt64) : List Pairing → UInt64 → UInt64
  | [], mask => mask
  | t::ts, mask =>
    let z := rows m t.budget full t.cols[j]! t.rows[i]! mask
    if z == full then z else applyTables m i j full ts z

abbrev Jobs := Array Nat

def base (m : Nat) := 2^m
def full (m : Nat) : UInt64 := (base m - 1).toUInt64

@[inline] def update (m n scale : Nat) (total : UInt64) (ts : List Pairing)
    (a : Jobs) (i j : Nat) (mask : UInt64) : Jobs :=
  let z := applyTables m i j total ts mask
  if z == total then a else a.push ((i*n+j)*scale + z.toNat % scale)

def startRow (m n scale : Nat) (total : UInt64) (ts : List Pairing)
    (i : Nat) : Nat → Jobs → Jobs
  | 0, a => a
  | j+1, a => startRow m n scale total ts i j (update m n scale total ts a i j 0)

def start (m n scale : Nat) (total : UInt64) (ts : List Pairing) : Nat → Jobs → Jobs
  | 0, a => a
  | i+1, a => start m n scale total ts i (startRow m n scale total ts i n a)

def resume (m n scale : Nat) (total : UInt64) (ts : List Pairing) (todo : Jobs) :=
  todo.foldl (fun a z =>
    let ij := z/scale
    update m n scale total ts a (ij/n) (ij%n) (z%scale).toUInt64) #[]

/-- Group several middle words into one pass over the outstanding pairs. -/
def groups : List Source → List (List Source)
  | [] => []
  | a::b::c::d::e::xs => [a,b,c,d,e] :: groups xs
  | xs => [xs]

def advance (m pass : Nat) (todo : Option Jobs) (xs : List Source) : Option Jobs :=
  if todo.any (fun a => a.isEmpty) then todo else
  let ts := xs.map (table m pass)
  match todo with
  | none => some (start m (size m) (base m) (full m) ts (size m) #[])
  | some a => some (resume m (size m) (base m) (full m) ts a)

def run (m : Nat) (xs : List Source) : Bool :=
  let gs := groups xs
  let a := (gs.take 1).foldl (advance m 2) none
  let b := gs.foldl (advance m 1) a
  let c := gs.foldl (advance m 0) b
  c.any (fun v => v.isEmpty)

abbrev Inputs := List (Nat × Source)

def keys (xs : Inputs) := (xs.map Prod.fst).eraseDups.toArray

def withKey (xs : Inputs) (k : Nat) := (xs.filter fun t => t.1 == k).map Prod.snd

def check (m split : Nat) (xs : Inputs) : Bool :=
  let ks := keys xs
  Slices.all (fun i => run m (withKey xs ks[i]!)) 0 ks.size split

end UnitriangularModularDiameter.Exact.GapSearch
