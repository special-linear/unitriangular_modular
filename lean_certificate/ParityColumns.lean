module

/-! # Two columns with two adjacent parities modulo ten

The last two columns, up to simultaneous negation within each free row,
are augmented by the parities at (1,2) and (2,3). Each of the two bits
toggles precisely at its own generator, independently of the sign.
The five digits therefore have radices 104, 104, 52, 52 and 10. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ParityColumns

set_option autoImplicit false

abbrev R := Fin 10
abbrev Color := Fin 5
abbrev Row := R × R × Fin 2

def codes : Vector Nat 100 :=
  #v[0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 6, 7, 8,
     9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
     22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
     35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
     48, 49, 50, 51, 50, 49, 48, 47, 36, 45, 44, 43, 42,
     41, 40, 39, 38, 37, 26, 35, 34, 33, 32, 31, 30, 29,
     28, 27, 16, 25, 24, 23, 22, 21, 20, 19, 18, 17, 6,
     15, 14, 13, 12, 11, 10, 9, 8, 7]

def reps : Vector Nat 52 :=
  #v[0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16,
     17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
     30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
     43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]

def radix (i : Nat) : Nat := if i < 2 then 104 else if i < 4 then 52 else if i = 4 then 10 else 1

def weight : Nat → Nat
  | 0 => 1
  | 1 => 104
  | 2 => 10816
  | 3 => 562432
  | 4 => 29246464
  | _ => 292464640

def size : Nat := 292464640

@[inline] def code (i : Nat) (x : Row) : Nat :=
  if i < 4 then codes[(x.1.val + 10*x.2.1.val) % 100] +
    (if i < 2 then 52*x.2.2.val else 0)
  else if i = 4 then x.2.1.val else 0

def unpack (i j : Nat) : Row :=
  if i < 4 then
    let x := reps[j%52]
    (Fin.ofNat 10 x, Fin.ofNat 10 (x/10), Fin.ofNat 2 (j/52))
  else if i = 4 then (1, Fin.ofNat 10 j, 0) else (0, 1, 0)

def add (x y : Row) (s : R) : Row :=
  (x.1+s*y.1, x.2.1+s*y.2.1, x.2.2 + 1)

def changeRow (i x y : Nat) (s : R) : Nat :=
  code i (add (unpack i x) (unpack (i+1) y) s)

structure Table where
  plus : Vector (Vector Nat 10816) 5
  minus : Vector (Vector Nat 10816) 5

def table : Table :=
  let f (s : R) (i : Color) := Vector.ofFn (n := 10816) fun j =>
    weight i.val * changeRow i.val (j.val % radix i.val) (j.val / radix i.val) s
  ⟨Vector.ofFn (f 1), Vector.ofFn (f (-1))⟩

@[inline] def jump (tbs : Table) (k : Nat) (i : Color) (neg : Bool) : Nat :=
  let t := k / weight i.val
  let j := t % (radix i.val * radix (i.val+1))
  let tab := if neg then tbs.minus else tbs.plus
  k - weight i.val * (t % radix i.val) + tab[i.val][j % 10816]

@[inline] def visit (a : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if a[i]! == 0 then a.set! i v else a

def layer (tbs : Table) (a : ByteArray) (d : UInt8) : ByteArray := Id.run do
  let mut b := a
  for k in [0:size] do
    if b[k]! == d then
      b := visit b (jump tbs k 0 false) (d+1)
      b := visit b (jump tbs k 0 true) (d+1)
      b := visit b (jump tbs k 1 false) (d+1)
      b := visit b (jump tbs k 1 true) (d+1)
      b := visit b (jump tbs k 2 false) (d+1)
      b := visit b (jump tbs k 2 true) (d+1)
      b := visit b (jump tbs k 3 false) (d+1)
      b := visit b (jump tbs k 3 true) (d+1)
      b := visit b (jump tbs k 4 false) (d+1)
      b := visit b (jump tbs k 4 true) (d+1)
  return b

def generate (tbs : Table) (depth : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity size
  for _ in [0:size] do b := b.push 0
  b := b.set! 0 1
  for d in [1:depth+1] do b := layer tbs b d.toUInt8
  return b

@[inline] def dist (a : ByteArray) (k : Nat) := a[k]!.toNat - 1

@[inline] def safe (tbs : Table) (a : ByteArray) (k : Nat) (i : Color) : Bool :=
  let d := dist a k
  decide (d ≤ dist a (jump tbs k i false) + 1) && decide (d ≤ dist a (jump tbs k i true) + 1)

def validAt (tbs : Table) (a : ByteArray) (k : Nat) : Bool :=
  safe tbs a k 0 && safe tbs a k 1 && safe tbs a k 2 && safe tbs a k 3 && safe tbs a k 4

def valid (tbs : Table) (a : ByteArray) : Nat → Bool
  | 0 => decide (dist a 0 = 0)
  | k+1 => validAt tbs a k && valid tbs a k


structure Entries where
  a01 : R
  a02 : R
  a03 : R
  a04 : R
  a05 : R
  a12 : R
  a13 : R
  a14 : R
  a15 : R
  a23 : R
  a24 : R
  a25 : R
  a34 : R
  a35 : R
  a45 : R
  deriving BEq

def zero : Entries := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def target (z : R) : Entries := ⟨0, 0, 0, 0, 5, 0, 0, 5, 0, z, 0, 0, 0, 0, 0⟩

@[inline] def parity (x : R) : Fin 2 := ⟨x.val % 2, by omega⟩

def row (b : Entries) : Fin 6 → Row
  | 0 => (b.a04, b.a05, parity b.a01)
  | 1 => (b.a14, b.a15, parity b.a12)
  | 2 => (b.a24, b.a25, parity b.a23)
  | 3 => (b.a34, b.a35, parity b.a34)
  | 4 => (1, b.a45, parity b.a45)
  | 5 => (0, 1, 0)

def reflect (b : Entries) : Entries :=
  ⟨b.a45, b.a35, b.a25, b.a15, b.a05, b.a34, b.a24, b.a14, b.a04, b.a23, b.a13, b.a03, b.a12, b.a02, b.a01⟩

@[inline] def key (x : Fin 6 → Row) : Nat :=
  code 0 (x 0) + 104 * code 1 (x 1) + 10816 * code 2 (x 2) +
    562432 * code 3 (x 3) + 29246464 * code 4 (x 4)

def left (b : Entries) (s : R) : Color → Entries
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

def right (b : Entries) (s : R) : Color → Entries
  | 0 => { b with
      a01 := b.a01 + s }
  | 1 => { b with
      a02 := b.a02 + s * b.a01
      a12 := b.a12 + s }
  | 2 => { b with
      a03 := b.a03 + s * b.a02
      a13 := b.a13 + s * b.a12
      a23 := b.a23 + s }
  | 3 => { b with
      a04 := b.a04 + s * b.a03
      a14 := b.a14 + s * b.a13
      a24 := b.a24 + s * b.a23
      a34 := b.a34 + s }
  | 4 => { b with
      a05 := b.a05 + s * b.a04
      a15 := b.a15 + s * b.a14
      a25 := b.a25 + s * b.a24
      a35 := b.a35 + s * b.a34
      a45 := b.a45 + s }

def forbid (mask j : Nat) : Nat :=
  ((2^j - 1) >>> 1) ||| ((mask >>> (j+2)) <<< (j+2))

/-- The mask of used colors permits normalizing their first signs.
The middle color is marked in advance to leave both of its signs free. -/
def check (a : ByteArray) : Nat → Nat → Nat → Nat → R → Entries → Entries → Bool
  | k, mask, used, last, prev, b, c =>
    decide (k < dist a (key (row b))) || decide (k < dist a (key (row c))) ||
    decide (k < dist a (key (row (reflect b)))) || decide (k < dist a (key (row (reflect c)))) ||
    match k with
    | 0 => b != zero
    | t+1 =>
      (b != zero) && (List.finRange 5).all fun i =>
        mask.testBit i.val || [(1:R),-1].all fun s =>
          (last == i.val && prev != s) || (s != 1 && !used.testBit i.val) ||
            check a t (forbid mask i.val) (used ||| 2^i.val) i.val s (left b (-s) i) (right c s i)

def certificate (budget depth : Nat) : Bool :=
  let a := generate table depth
  valid table a size && check a budget 0 4 5 0 (target 4) (target 6)

end UnitriangularModularDiameter.Exact.ParityColumns
