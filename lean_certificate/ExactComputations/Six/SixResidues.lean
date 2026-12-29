module

public import SixRelay

/-! # Six-row matrices modulo six in two residue fields

Signs affect only the ternary component. Group the ternary matrices
by those signs and keep one binary mask per group. The adjacent entry
in the first row is determined by the parity of the layer. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Chinese

set_option autoImplicit false

abbrev T := E 2
abbrev B := E 1
abbrev M := E 5

@[inline] def mix (t : R 2) (b : R 1) : R 5 := head (4*t.val + 3*b.val)

def pair (t : T) (b : B) : M :=
  ⟨mix t.a01 b.a01,mix t.a02 b.a02,mix t.a12 b.a12,
   mix t.a03 b.a03,mix t.a13 b.a13,mix t.a23 b.a23,
   mix t.a04 b.a04,mix t.a14 b.a14,mix t.a24 b.a24,
   mix t.a34 b.a34,mix t.a05 b.a05,mix t.a15 b.a15,
   mix t.a25 b.a25,mix t.a35 b.a35,mix t.a45 b.a45⟩

def ternary (g : M) : T :=
  ⟨head g.a01.val,head g.a02.val,head g.a12.val,
   head g.a03.val,head g.a13.val,head g.a23.val,
   head g.a04.val,head g.a14.val,head g.a24.val,
   head g.a34.val,head g.a05.val,head g.a15.val,
   head g.a25.val,head g.a35.val,head g.a45.val⟩

def binary (g : M) : B :=
  ⟨head g.a01.val,head g.a02.val,head g.a12.val,
   head g.a03.val,head g.a13.val,head g.a23.val,
   head g.a04.val,head g.a14.val,head g.a24.val,
   head g.a34.val,head g.a05.val,head g.a15.val,
   head g.a25.val,head g.a35.val,head g.a45.val⟩

def parity (b : B) := (b.a01+b.a12+b.a23+b.a34+b.a45).val

def size := 16384

def indexB (b : B) := Relay.code b / 2

def recover (p j : Nat) : B :=
  let b := read 1 (j+j)
  {b with a01 := head (p + parity b)}

def trits := 14348907

structure Classes where
  reps : Array Nat
  slot : Array Nat

def classes (n : Nat) : Classes := Id.run do
  let mut reps := #[]
  let mut slot := Array.replicate n 0
  for i in [0:n] do
    if slot[i]! == 0 then
      let g := read 2 i
      let base := 32*reps.size+1
      reps := reps.push i
      for s in [0:32] do
        let j := Relay.code (flip s g)
        if j < n then slot := slot.set! j (base+s)
  return ⟨reps,slot⟩

@[inline] def addr (c : Classes) (t : T) := (c.slot[Relay.code t]! - 1) / 32
def rep (c : Classes) (i : Nat) := read 2 c.reps[i]!

def slotOK (c : Classes) (j : Nat) :=
  let t := read 2 j
  let s := (c.slot[Relay.code t]! - 1) % 32
  decide (addr c t < c.reps.size) && flip s (rep c (addr c t)) == t

def complete (c : Classes) := Slices.all (slotOK c) 0 trits 2

/-! ## Pulling back a binary subset by one row operation

Each switch exchanges disjoint pairs of bits a fixed distance apart.
The two signs of a letter use the same switches, so their two source
masks can be combined before the permutation. -/

def mask (p : Nat → Bool) : Nat := Id.run do
  let mut z := 0
  for i in [0:size] do z := (z <<< 1) + (p (size-1-i)).toNat
  return z

def full := (1 <<< size : Nat) - 1

structure Switch where
  dist : Nat
  low : Nat
  stay : Nat

def switch (bit : Nat) (control : Option Nat) : Switch :=
  let d := 1 <<< bit
  let a := mask fun i => !i.testBit bit && (control.all fun c => i.testBit c)
  ⟨d,a,full ^^^ (a ||| (a <<< d))⟩

def Switch.disjoint (s : Switch) :=
  let b := s.low <<< s.dist
  (s.stay &&& (s.low ||| b)) == 0 && (s.low &&& b) == 0

def Switch.apply (s : Switch) (z : Nat) :=
  (z &&& s.stay) ||| ((z >>> s.dist) &&& s.low) ||| ((z &&& s.low) <<< s.dist)

def Switch.source (s : Switch) (i : Nat) :=
  if s.stay.testBit i then i else if s.low.testBit i then i+s.dist else i-s.dist

def switches : Color → List Switch
  | 0 => [switch 0 (some 1),switch 2 (some 3),switch 5 (some 6),switch 9 (some 10)]
  | 1 => [switch 1 none,switch 3 (some 4),switch 6 (some 7),switch 10 (some 11)]
  | 2 => [switch 4 none,switch 7 (some 8),switch 11 (some 12)]
  | 3 => [switch 8 none,switch 12 (some 13)]
  | 4 => [switch 13 none]

def source (ss : List Switch) (j : Nat) := ss.foldr Switch.source j

def validIndex (i : Nat) : Bool :=
  let b := read 1 i
  recover (parity b) (indexB b) == b &&
    (List.finRange 5).all fun t =>
      let y := move b (t,false)
      y == move b (t,true) && parity y == 1-parity b &&
        source (switches t) (indexB b) == indexB y

@[inline] def pull (t : Color) (z : Nat) : Nat :=
  if z == 0 || z == full then z
  else (switches t).foldl (fun w s => s.apply w) z

abbrev Layer (c : Classes) := Vector Nat c.reps.size

structure Line where
  pos : Nat
  neg : Nat

def links (c : Classes) (i : Nat) (t : Color) :=
  let g := rep c i
  Line.mk (addr c (move g (t,false))) (addr c (move g (t,true)))

abbrev Edges (c : Classes) := Vector (Vector Line 5) c.reps.size

def edges (c : Classes) : Edges c :=
  Vector.ofFn fun i => Vector.ofFn (links c i.val)

def start (c : Classes) : Layer c := Vector.ofFn fun i => if rep c i.val == zero then 1 else 0

variable {c : Classes}

@[inline] def branch (a : Layer c) (u : Vector Line 5) (t : Color) :=
  let l := u[t.val]
  pull t (atN a l.pos ||| atN a l.neg)

@[inline] def unite (a : Layer c) (u : Vector Line 5) :=
  branch a u 0 ||| branch a u 1 ||| branch a u 2 ||| branch a u 3 ||| branch a u 4

@[noinline] def step (e : Edges c) (a : Layer c) : Layer c :=
  Vector.ofFn fun i => unite a e[i.val]

def layer (c : Classes) (e : Edges c) : Nat → Layer c
  | 0 => start c
  | k+1 => step e (layer c e k)

def holes (a : Layer c) : Layer c :=
  Vector.ofFn fun i => full ^^^ a[i.val]

def closed (a : Layer c) := every (fun i => atN a i == full) c.reps.size

end UnitriangularModularDiameter.Exact.FoldedSix.Chinese
