module

/-! # Two columns modulo six and one modulo two

Keep columns six and seven modulo six, and column five modulo two.
The bit in the third component is unchanged by negating the whole row.
It increases the radix from 20 to 40 for exactly the first four rows. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.MixedColumns

set_option autoImplicit false

abbrev R := Fin 6
abbrev Color := Fin 6
abbrev Row := R × R × Fin 2

def codes : Vector Nat 36 :=
  #v[0, 1, 2, 3, 2, 1, 4, 5, 6, 7, 8, 9,
     10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 18, 17,
     10, 15, 14, 13, 12, 11, 4, 9, 8, 7, 6, 5]

def reps : Vector Nat 20 :=
  #v[0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13,
     14, 15, 16, 17, 18, 19, 20, 21]

def radix (i : Nat) : Nat := if i < 4 then 40 else if i = 4 then 20 else if i = 5 then 6 else 1

def weight : Nat → Nat
  | 0 => 1
  | 1 => 40
  | 2 => 1600
  | 3 => 64000
  | 4 => 2560000
  | 5 => 51200000
  | _ => 307200000

def size : Nat := 307200000

@[inline] def code (i : Nat) (x : Row) : Nat :=
  if i < 5 then codes[(x.1.val + 6*x.2.1.val) % 36] +
    (if i < 4 then 20*x.2.2.val else 0)
  else if i = 5 then x.2.1.val else 0

def unpack (i j : Nat) : Row :=
  if i < 5 then
    let x := reps[j%20]
    (Fin.ofNat 6 x, Fin.ofNat 6 (x/6), if i = 4 then 1 else Fin.ofNat 2 (j/20))
  else if i = 5 then (1, Fin.ofNat 6 j, 0) else (0, 1, 0)

def add (x y : Row) (s : R) : Row :=
  (x.1+s*y.1, x.2.1+s*y.2.1, x.2.2 + y.2.2)

def changeRow (i x y : Nat) (s : R) : Nat :=
  code i (add (unpack i x) (unpack (i+1) y) s)

structure Table where
  plus : Vector (Vector Nat 1600) 6
  minus : Vector (Vector Nat 1600) 6

def table : Table :=
  let f (s : R) (i : Color) := Vector.ofFn (n := 1600) fun j =>
    weight i.val * changeRow i.val (j.val % radix i.val) (j.val / radix i.val) s
  ⟨Vector.ofFn (f 1), Vector.ofFn (f (-1))⟩

@[inline] def jump (tbs : Table) (k : Nat) (i : Color) (neg : Bool) : Nat :=
  let t := k / weight i.val
  let j := t % (radix i.val * radix (i.val+1))
  let tab := if neg then tbs.minus else tbs.plus
  k - weight i.val * (t % radix i.val) + tab[i.val][j % 1600]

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
      b := visit b (jump tbs k 5 false) (d+1)
      b := visit b (jump tbs k 5 true) (d+1)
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
  safe tbs a k 0 && safe tbs a k 1 && safe tbs a k 2 && safe tbs a k 3 && safe tbs a k 4 &&
    safe tbs a k 5

def valid (tbs : Table) (a : ByteArray) : Nat → Bool
  | 0 => decide (dist a 0 = 0)
  | k+1 => validAt tbs a k && valid tbs a k


structure Entries where
  a01 : R
  a02 : R
  a03 : R
  a04 : R
  a05 : R
  a06 : R
  a12 : R
  a13 : R
  a14 : R
  a15 : R
  a16 : R
  a23 : R
  a24 : R
  a25 : R
  a26 : R
  a34 : R
  a35 : R
  a36 : R
  a45 : R
  a46 : R
  a56 : R
  deriving BEq

def zero : Entries := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def target : Entries := ⟨0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def parity (x : R) : Fin 2 := ⟨x.val % 2, by omega⟩

def row (b : Entries) : Fin 7 → Row
  | 0 => (b.a05, b.a06, parity b.a04)
  | 1 => (b.a15, b.a16, parity b.a14)
  | 2 => (b.a25, b.a26, parity b.a24)
  | 3 => (b.a35, b.a36, parity b.a34)
  | 4 => (b.a45, b.a46, 1)
  | 5 => (1, b.a56, 0)
  | 6 => (0, 1, 0)

def reflect (b : Entries) : Entries :=
  ⟨b.a56, b.a46, b.a36, b.a26, b.a16, b.a06, b.a45, b.a35, b.a25, b.a15, b.a05,
   b.a34, b.a24, b.a14, b.a04, b.a23, b.a13, b.a03, b.a12, b.a02, b.a01⟩

@[inline] def key (x : Fin 7 → Row) : Nat :=
  code 0 (x 0) + 40 * code 1 (x 1) + 1600 * code 2 (x 2) +
    64000 * code 3 (x 3) + 2560000 * code 4 (x 4) + 51200000 * code 5 (x 5)

def left (b : Entries) (s : R) : Color → Entries
  | 0 => { b with
      a01 := b.a01 + s
      a02 := b.a02 + s * b.a12
      a03 := b.a03 + s * b.a13
      a04 := b.a04 + s * b.a14
      a05 := b.a05 + s * b.a15
      a06 := b.a06 + s * b.a16 }
  | 1 => { b with
      a12 := b.a12 + s
      a13 := b.a13 + s * b.a23
      a14 := b.a14 + s * b.a24
      a15 := b.a15 + s * b.a25
      a16 := b.a16 + s * b.a26 }
  | 2 => { b with
      a23 := b.a23 + s
      a24 := b.a24 + s * b.a34
      a25 := b.a25 + s * b.a35
      a26 := b.a26 + s * b.a36 }
  | 3 => { b with
      a34 := b.a34 + s
      a35 := b.a35 + s * b.a45
      a36 := b.a36 + s * b.a46 }
  | 4 => { b with
      a45 := b.a45 + s
      a46 := b.a46 + s * b.a56 }
  | 5 => { b with
      a56 := b.a56 + s }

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
  | 5 => { b with
      a06 := b.a06 + s * b.a05
      a16 := b.a16 + s * b.a15
      a26 := b.a26 + s * b.a25
      a36 := b.a36 + s * b.a35
      a46 := b.a46 + s * b.a45
      a56 := b.a56 + s }

def forbid (mask j : Nat) : Nat :=
  ((2^j - 1) >>> 1) ||| ((mask >>> (j+2)) <<< (j+2))

/-- All first signs may be fixed since each target entry equals its negative off the diagonal. -/
def check (a : ByteArray) : Nat → Nat → Nat → Nat → R → Entries → Entries → Bool
  | k, mask, used, last, prev, b, c =>
    decide (k < dist a (key (row b))) || decide (k < dist a (key (row c))) ||
    decide (k < dist a (key (row (reflect b)))) || decide (k < dist a (key (row (reflect c)))) ||
    match k with
    | 0 => b != zero
    | t+1 =>
      (b != zero) && (List.finRange 6).all fun i =>
        mask.testBit i.val || [(1:R),-1].all fun s =>
          (last == i.val && prev != s) || (s != 1 && !used.testBit i.val) ||
            check a t (forbid mask i.val) (used ||| 2^i.val) i.val s (left b (-s) i) (right c s i)

def certificate (budget depth : Nat) : Bool :=
  let a := generate table depth
  valid table a size && check a budget 0 0 6 0 target target

end UnitriangularModularDiameter.Exact.MixedColumns
