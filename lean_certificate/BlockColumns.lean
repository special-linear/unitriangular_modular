module

/-! # A normalized rectangular block in size eight modulo four

Write the last three columns as a rectangle T over a unitriangular block D.
Keep the five rows of T D⁻¹ up to independent signs. The first five colors
act by row operations using (1,0,0) as the sixth row. The last two act on
all five rows by column operations. Three bits record the parities of
the adjacent entries at colors 4, 6 and 7 (one-based). -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BlockColumns

set_option autoImplicit false

abbrev R := Fin 4
abbrev Color := Fin 7
abbrev Triple := R × R × R

def codes : Vector Nat 64 :=
  #v[0, 1, 2, 1, 3, 4, 5, 6, 7, 8, 9, 8, 3, 6, 5, 4,
     10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
     26, 27, 28, 27, 29, 30, 31, 32, 33, 34, 35, 34, 29, 32, 31, 30,
     10, 13, 12, 11, 22, 25, 24, 23, 18, 21, 20, 19, 14, 17, 16, 15]

def reps : Vector Nat 36 :=
  #v[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 16, 17,
     18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
     30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42]

def size : Nat := 483729408
def blockSize : Nat := 60466176

@[inline] def code (x : Triple) : Nat :=
  codes[(x.1.val + 4*x.2.1.val + 16*x.2.2.val) % 64]

def unpack (j : Nat) : Triple :=
  let v := reps[j%36]
  (Fin.ofNat 4 v, Fin.ofNat 4 (v/4), Fin.ofNat 4 (v/16))

def add (x y : Triple) (s : R) : Triple :=
  (x.1 + s*y.1, x.2.1 + s*y.2.1, x.2.2 + s*y.2.2)

def shear (x : Triple) (s : R) (last : Bool) : Triple :=
  if last then (x.1, x.2.1, x.2.2 - s*x.2.1) else (x.1, x.2.1 - s*x.1, x.2.2)

def weight : Nat → Nat
  | 0 => 1
  | 1 => 36
  | 2 => 1296
  | 3 => 46656
  | _ => 1679616

def toggle (p i : Nat) : Nat :=
  if i = 3 then p ^^^ 4 else if i = 5 then p ^^^ 1 else if i = 6 then p ^^^ 2 else p

def sign (neg : Bool) : R := if neg then -1 else 1

structure Table where
  rows : Vector (Vector Nat 1296) 5
  second : Vector Nat 36
  third : Vector Nat 36

def buildTable (neg : Bool) : Table :=
  let s := sign neg
  let f (i : Fin 5) := Vector.ofFn (n := 1296) fun j =>
    weight i.val * code (add (unpack (j.val%36)) (unpack (j.val/36)) s)
  let g (last : Bool) := Vector.ofFn (n := 36) fun j => code (shear (unpack j.val) s last)
  ⟨Vector.ofFn f, g false, g true⟩

@[inline] def join (a b c d e p : Nat) : Nat :=
  a + 36*b + 1296*c + 46656*d + 1679616*e + blockSize*p

def positive : Table := buildTable false
def negative : Table := buildTable true

def table (neg : Bool) : Table := if neg then negative else positive

@[inline] def jump (k : Nat) (i : Color) (neg : Bool) : Nat :=
  let tbs := table neg
  let p := toggle (k / blockSize) i.val
  let z := k % blockSize
  if h : i.val < 5 then
    let w := weight i.val
    let a := z / w
    let j := if i.val = 4 then a + 36 else a
    z - w*(a%36) + tbs.rows[i.val][j%1296] + blockSize*p
  else
    let t := if i.val = 6 then tbs.third else tbs.second
    join t[z%36] t[z/36%36] t[z/1296%36] t[z/46656%36] t[z/1679616%36] p

@[inline] def visit (a : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if a[i]! == 0 then a.set! i v else a

def layer (a : ByteArray) (d : UInt8) : ByteArray := Id.run do
  let mut b := a
  for k in [0:size] do
    if b[k]! == d then
      b := visit b (jump k 0 false) (d+1)
      b := visit b (jump k 0 true) (d+1)
      b := visit b (jump k 1 false) (d+1)
      b := visit b (jump k 1 true) (d+1)
      b := visit b (jump k 2 false) (d+1)
      b := visit b (jump k 2 true) (d+1)
      b := visit b (jump k 3 false) (d+1)
      b := visit b (jump k 3 true) (d+1)
      b := visit b (jump k 4 false) (d+1)
      b := visit b (jump k 4 true) (d+1)
      b := visit b (jump k 5 false) (d+1)
      b := visit b (jump k 5 true) (d+1)
      b := visit b (jump k 6 false) (d+1)
      b := visit b (jump k 6 true) (d+1)
  return b

def generate (depth : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity size
  for _ in [0:size] do b := b.push 0
  b := b.set! 0 1
  for d in [1:depth+1] do b := layer b d.toUInt8
  return b

@[inline] def dist (a : ByteArray) (k : Nat) := a[k]!.toNat - 1

@[inline] def safe (a : ByteArray) (k : Nat) (i : Color) : Bool :=
  let d := dist a k
  decide (d ≤ dist a (jump k i false) + 1) && decide (d ≤ dist a (jump k i true) + 1)

def validAt (a : ByteArray) (k : Nat) : Bool :=
  safe a k 0 && safe a k 1 && safe a k 2 && safe a k 3 && safe a k 4 &&
    safe a k 5 && safe a k 6

def valid (a : ByteArray) : Nat → Bool
  | 0 => decide (dist a 0 = 0)
  | k+1 => validAt a k && valid a k


structure Entries where
  a01 : R
  a02 : R
  a03 : R
  a04 : R
  a05 : R
  a06 : R
  a07 : R
  a12 : R
  a13 : R
  a14 : R
  a15 : R
  a16 : R
  a17 : R
  a23 : R
  a24 : R
  a25 : R
  a26 : R
  a27 : R
  a34 : R
  a35 : R
  a36 : R
  a37 : R
  a45 : R
  a46 : R
  a47 : R
  a56 : R
  a57 : R
  a67 : R
  deriving BEq

def zero : Entries :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def target : Entries :=
  ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0,
   0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def normalized (b : Entries) (x y z : R) : Triple :=
  let u := y - x*b.a56
  (x, u, z - x*b.a57 - u*b.a67)

@[inline] def row (b : Entries) : Fin 6 → Triple
  | 0 => normalized b b.a05 b.a06 b.a07
  | 1 => normalized b b.a15 b.a16 b.a17
  | 2 => normalized b b.a25 b.a26 b.a27
  | 3 => normalized b b.a35 b.a36 b.a37
  | 4 => normalized b b.a45 b.a46 b.a47
  | 5 => (1,0,0)

def reflect (b : Entries) : Entries :=
  ⟨b.a67, b.a57, b.a47, b.a37, b.a27, b.a17, b.a07, b.a56, b.a46, b.a36,
   b.a26, b.a16, b.a06, b.a45, b.a35, b.a25, b.a15, b.a05, b.a34, b.a24,
   b.a14, b.a04, b.a23, b.a13, b.a03, b.a12, b.a02, b.a01⟩

@[inline] def bits (b : Entries) : Nat :=
  b.a56.val % 2 + 2*(b.a67.val % 2) + 4*(b.a34.val % 2)

@[inline] def key (b : Entries) : Nat :=
  join (code (row b 0)) (code (row b 1)) (code (row b 2))
    (code (row b 3)) (code (row b 4)) (bits b)

def left (b : Entries) (s : R) : Color → Entries
  | 0 => { b with
      a01 := b.a01 + s
      a02 := b.a02 + s * b.a12
      a03 := b.a03 + s * b.a13
      a04 := b.a04 + s * b.a14
      a05 := b.a05 + s * b.a15
      a06 := b.a06 + s * b.a16
      a07 := b.a07 + s * b.a17 }
  | 1 => { b with
      a12 := b.a12 + s
      a13 := b.a13 + s * b.a23
      a14 := b.a14 + s * b.a24
      a15 := b.a15 + s * b.a25
      a16 := b.a16 + s * b.a26
      a17 := b.a17 + s * b.a27 }
  | 2 => { b with
      a23 := b.a23 + s
      a24 := b.a24 + s * b.a34
      a25 := b.a25 + s * b.a35
      a26 := b.a26 + s * b.a36
      a27 := b.a27 + s * b.a37 }
  | 3 => { b with
      a34 := b.a34 + s
      a35 := b.a35 + s * b.a45
      a36 := b.a36 + s * b.a46
      a37 := b.a37 + s * b.a47 }
  | 4 => { b with
      a45 := b.a45 + s
      a46 := b.a46 + s * b.a56
      a47 := b.a47 + s * b.a57 }
  | 5 => { b with
      a56 := b.a56 + s
      a57 := b.a57 + s * b.a67 }
  | 6 => { b with
      a67 := b.a67 + s }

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
  | 6 => { b with
      a07 := b.a07 + s * b.a06
      a17 := b.a17 + s * b.a16
      a27 := b.a27 + s * b.a26
      a37 := b.a37 + s * b.a36
      a47 := b.a47 + s * b.a46
      a57 := b.a57 + s * b.a56
      a67 := b.a67 + s }

def forbid (mask j : Nat) : Nat :=
  ((2^j - 1) >>> 1) ||| ((mask >>> (j+2)) <<< (j+2))

/-- All first signs may be fixed since each target entry equals its negative off the diagonal. -/
def check (a : ByteArray) : Nat → Nat → Nat → Nat → R → Entries → Entries → Bool
  | k, mask, used, last, prev, b, c =>
    decide (k < dist a (key b)) || decide (k < dist a (key c)) ||
    decide (k < dist a (key (reflect b))) || decide (k < dist a (key (reflect c))) ||
    match k with
    | 0 => b != zero
    | t+1 =>
      (b != zero) && (List.finRange 7).all fun i =>
        mask.testBit i.val || [(1:R),-1].all fun s =>
          (last == i.val && prev != s) || (s != 1 && !used.testBit i.val) ||
            check a t (forbid mask i.val) (used ||| 2^i.val) i.val s (left b (-s) i) (right c s i)

def certificate (budget depth : Nat) : Bool :=
  let a := generate depth
  valid a size && check a budget 0 0 7 0 target target

end UnitriangularModularDiameter.Exact.BlockColumns
