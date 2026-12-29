module

/-! # The last three columns in dimension seven modulo four

Rows 0 through 3 are triples up to a common sign. There are 36 classes.
Row 4 has two free entries, row 5 one, and row 6 is fixed. Each move
depends only on two consecutive rows, so small tables suffice to compute
all neighbors in the quotient. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FourColumns

set_option autoImplicit false

abbrev R := Fin 4
abbrev Mat := Vector (Vector R 7) 7
abbrev Color := Fin 6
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

def radix (i : Nat) : Nat := if i < 4 then 36 else if i = 4 then 16 else if i = 5 then 4 else 1

def weight : Nat → Nat
  | 0 => 1
  | 1 => 36
  | 2 => 1296
  | 3 => 46656
  | 4 => 1679616
  | 5 => 26873856
  | _ => 107495424

def size : Nat := 107495424

@[inline] def code (i : Nat) (x : Triple) : Nat :=
  if i < 4 then codes[(x.1.val + 4*x.2.1.val + 16*x.2.2.val) % 64]
  else if i = 4 then x.2.1.val + 4*x.2.2.val
  else if i = 5 then x.2.2.val else 0

def unpack (i j : Nat) : Triple :=
  if i < 4 then
    let x := reps[j%36]
    (Fin.ofNat 4 x, Fin.ofNat 4 (x/4), Fin.ofNat 4 (x/16))
  else if i = 4 then (1, Fin.ofNat 4 j, Fin.ofNat 4 (j/4))
  else if i = 5 then (0, 1, Fin.ofNat 4 j) else (0, 0, 1)

def add (x y : Triple) (s : R) : Triple :=
  (x.1+s*y.1, x.2.1+s*y.2.1, x.2.2+s*y.2.2)

def changeRow (i x y : Nat) (s : R) : Nat :=
  code i (add (unpack i x) (unpack (i+1) y) s)

/-- Each stored digit is pre-multiplied by its place value. -/
def changes (i : Nat) (s : R) : Vector Nat 1296 := Vector.ofFn fun j =>
  weight i * changeRow i (j.val % radix i) (j.val / radix i) s

def positive : Vector (Vector Nat 1296) 6 := Vector.ofFn (fun i => changes i.val 1)
def negative : Vector (Vector Nat 1296) 6 := Vector.ofFn (fun i => changes i.val (-1))

@[inline] def jump (k : Nat) (i : Color) (neg : Bool) : Nat :=
  let t := k / weight i.val
  let j := t % (radix i.val * radix (i.val+1))
  let tab := if neg then negative else positive
  k - weight i.val * (t % radix i.val) + tab[i.val][j % 1296]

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
  safe a k 0 && safe a k 1 && safe a k 2 && safe a k 3 && safe a k 4 && safe a k 5

def valid (a : ByteArray) : Nat → Bool
  | 0 => decide (dist a 0 = 0)
  | k+1 => validAt a k && valid a k

@[inline] def row (b : Mat) (i : Fin 7) : Triple :=
  (b[i.val][4], b[i.val][5], b[i.val][6])

@[inline] def reversedRow (b : Mat) (i : Fin 7) : Triple :=
  (b[2][6-i.val], b[1][6-i.val], b[0][6-i.val])

@[inline] def key (x : Fin 7 → Triple) : Nat :=
  code 0 (x 0) + 36 * code 1 (x 1) + 1296 * code 2 (x 2) + 46656 * code 3 (x 3) +
    1679616 * code 4 (x 4) + 26873856 * code 5 (x 5)

def left (b : Mat) (i : Color) (s : R) : Mat :=
  b.set i.val (Vector.ofFn fun j => b[i.val][j.val] + s * b[i.val+1][j.val])

def right (b : Mat) (i : Color) (s : R) : Mat :=
  Vector.ofFn fun j => b[j.val].set (i.val+1) (b[j.val][i.val+1] + s * b[j.val][i.val])

def forbid (mask j : Nat) : Nat :=
  ((2^j - 1) >>> 1) ||| ((mask >>> (j+2)) <<< (j+2))

def check (a : ByteArray) : Nat → Nat → Nat → R → Mat → Mat → Bool
  | k, mask, last, prev, b, c =>
    decide (k < dist a (key (row b))) || decide (k < dist a (key (row c))) ||
    decide (k < dist a (key (reversedRow b))) || decide (k < dist a (key (reversedRow c))) ||
    match k with
    | 0 => false
    | t+1 =>
      (b != Vector.ofFn (fun i => Vector.ofFn fun j => if i = j then 1 else 0)) &&
      (List.finRange 6).all fun i =>
        mask.testBit i.val || [(1:R),-1].all fun s =>
          (last == i.val && prev != s) ||
            check a t (forbid mask i.val) i.val s (left b i (-s)) (right c i s)

def witness : Mat :=
  #v[#v[1, 0, 0, 0, 0, 0, 2],
     #v[0, 1, 0, 0, 0, 2, 0],
     #v[0, 0, 1, 0, 2, 0, 0],
     #v[0, 0, 0, 1, 0, 0, 0],
     #v[0, 0, 0, 0, 1, 0, 0],
     #v[0, 0, 0, 0, 0, 1, 0],
     #v[0, 0, 0, 0, 0, 0, 1]]

def certificate (depth : Nat) : Bool :=
  let a := generate depth
  valid a size && check a 28 0 6 0 witness witness

end UnitriangularModularDiameter.Exact.FourColumns
