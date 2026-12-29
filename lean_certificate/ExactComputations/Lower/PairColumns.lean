module

/-! # The last two columns in size six

The four free pairs are taken modulo simultaneous negation. A common
radix of 41 allows the same indexing in moduli eight and nine.
Unused indices still undergo the local inequality test. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PairColumns

set_option autoImplicit false

abbrev R (m : Nat) := Fin (m+1)
abbrev Mat (m : Nat) := Vector (Vector (R m) 6) 6
abbrev Color := Fin 5
abbrev Pair (m : Nat) := R m × R m

structure Encoding (m : Nat) where
  codes : Vector Nat 81
  reps : Vector Nat 41

def mod8 : Encoding 7 :=
  ⟨#v[0, 1, 2, 3, 4, 3, 2, 1, 5, 6, 7, 8, 9, 10,
      11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
      25, 26, 27, 28, 29, 30, 31, 32, 33, 32, 31, 30, 21, 28,
      27, 26, 25, 24, 23, 22, 13, 20, 19, 18, 17, 16, 15, 14,
      5, 12, 11, 10, 9, 8, 7, 6, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   #v[0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16,
      17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
      31, 32, 33, 34, 35, 36, 0, 0, 0, 0, 0, 0, 0]⟩

def mod9 : Encoding 8 :=
  ⟨#v[0, 1, 2, 3, 4, 4, 3, 2, 1, 5, 6, 7, 8, 9,
      10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
      24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
      38, 39, 40, 32, 40, 39, 38, 37, 36, 35, 34, 33, 23, 31,
      30, 29, 28, 27, 26, 25, 24, 14, 22, 21, 20, 19, 18, 17,
      16, 15, 5, 13, 12, 11, 10, 9, 8, 7, 6],
   #v[0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
      32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩

variable {m : Nat} (enc : Encoding m)

def radix (i : Nat) : Nat := if i < 4 then 41 else if i = 4 then 9 else 1

def weight : Nat → Nat
  | 0 => 1
  | 1 => 41
  | 2 => 1681
  | 3 => 68921
  | 4 => 2825761
  | _ => 25431849

def size : Nat := 25431849

@[inline] def code (i : Nat) (x : Pair m) : Nat :=
  if i < 4 then enc.codes[(x.1.val + (m+1)*x.2.val) % 81]
  else if i = 4 then x.2.val else 0

def unpack (i j : Nat) : Pair m :=
  if i < 4 then
    let x := enc.reps[j%41]
    (Fin.ofNat (m+1) x, Fin.ofNat (m+1) (x/(m+1)))
  else if i = 4 then (1, Fin.ofNat (m+1) j) else (0, 1)

def add (x y : Pair m) (s : R m) : Pair m := (x.1+s*y.1, x.2+s*y.2)

def changeRow (i x y : Nat) (s : R m) : Nat :=
  code enc i (add (unpack enc i x) (unpack enc (i+1) y) s)

structure Table where
  plus : Vector (Vector Nat 1681) 5
  minus : Vector (Vector Nat 1681) 5

def table : Table :=
  let f (s : R m) (i : Color) := Vector.ofFn (n := 1681) fun j =>
    weight i.val * changeRow enc i.val (j.val % radix i.val) (j.val / radix i.val) s
  ⟨Vector.ofFn (f 1), Vector.ofFn (f (-1))⟩

@[inline] def jump (tbs : Table) (k : Nat) (i : Color) (neg : Bool) : Nat :=
  let t := k / weight i.val
  let j := t % (radix i.val * radix (i.val+1))
  let tab := if neg then tbs.minus else tbs.plus
  k - weight i.val * (t % radix i.val) + tab[i.val][j % 1681]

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

@[inline] def row (b : Mat m) (i : Fin 6) : Pair m :=
  (b[i.val][4], b[i.val][5])

@[inline] def reversedRow (b : Mat m) (i : Fin 6) : Pair m :=
  (b[1][5-i.val], b[0][5-i.val])

@[inline] def key (x : Fin 6 → Pair m) : Nat :=
  code enc 0 (x 0) + 41 * code enc 1 (x 1) + 1681 * code enc 2 (x 2) +
    68921 * code enc 3 (x 3) + 2825761 * code enc 4 (x 4)

def left (b : Mat m) (i : Color) (s : R m) : Mat m :=
  b.set i.val (Vector.ofFn fun j => b[i.val][j.val] + s * b[i.val+1][j.val])

def right (b : Mat m) (i : Color) (s : R m) : Mat m :=
  Vector.ofFn fun j => b[j.val].set (i.val+1) (b[j.val][i.val+1] + s * b[j.val][i.val])

def forbid (mask j : Nat) : Nat :=
  ((2^j - 1) >>> 1) ||| ((mask >>> (j+2)) <<< (j+2))

def check (a : ByteArray) : Nat → Nat → Nat → R m → Mat m → Mat m → Bool
  | k, mask, last, prev, b, c =>
    decide (k < dist a (key enc (row b))) || decide (k < dist a (key enc (row c))) ||
    decide (k < dist a (key enc (reversedRow b))) || decide (k < dist a (key enc (reversedRow c))) ||
    match k with
    | 0 => b != Vector.ofFn (fun i => Vector.ofFn fun j => if i = j then 1 else 0)
    | t+1 =>
      (b != Vector.ofFn (fun i => Vector.ofFn fun j => if i = j then 1 else 0)) &&
      (List.finRange 5).all fun i =>
        mask.testBit i.val || [(1:R m),-1].all fun s =>
          (last == i.val && prev != s) ||
            check a t (forbid mask i.val) i.val s (left b i (-s)) (right c i s)

def certificate (b c : Mat m) (budget depth : Nat) : Bool :=
  let tbs := table enc
  let a := generate tbs depth
  valid tbs a size && check enc a budget 0 5 0 b c

end UnitriangularModularDiameter.Exact.PairColumns
