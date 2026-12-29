module

/-! # Finite search for short binary transvection words

Each bit of a row encodes one coefficient of the lower triangular change of
basis. The permutation records the rightmost pivots in row order. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BinaryFlag

set_option autoImplicit false

variable {d n : Nat}

abbrev Rows (n : Nat) := Vector Nat n
abbrev Pivots (n : Nat) := Vector (Fin n) n

/-- Add column x to column y of a binary row. -/
@[inline] def col (r x y : Nat) : Nat :=
  if r.testBit x then r ^^^ 2^y else r

/-- Normalize the two rows whose pivots may have changed. -/
def advance (b : Rows n) (x y : Fin n) (exchange : Bool) : Rows n :=
  let f := fun i : Fin n => col b[i] x.val y.val
  Vector.ofFn fun i =>
    if i = x then
      if b[y].testBit x.val then f y else f x ^^^ f y
    else if i = y then
      if exchange then f x else f y
    else f i

@[inline] def rises (p : Pivots n) (x y : Fin n) : Bool := decide (p[x] < p[y])

@[inline] def swaps (b : Rows n) (p : Pivots n) (x y : Fin n) : Bool :=
  rises p x y || b[y].testBit x.val

@[inline] def nextCount (s : Nat) (p : Pivots n) (x y : Fin n) (exchange : Bool) : Nat :=
  if rises p x y then s + 1 else if exchange then s - 1 else s

@[inline] def permute (p : Pivots n) (x y : Fin n) (exchange : Bool) : Pivots n :=
  if exchange then p.swap x.val y.val else p

/-- Forbid a repeated color, a smaller commuting color, and any larger
forbidden color that commutes past the new letter. -/
@[inline] def block (mask j : Nat) : Nat :=
  ((2^j - 1) >>> 1) ||| 2^j ||| ((mask >>> (j+2)) <<< (j+2))

/-- True certifies that every allowed path is too long to reach the identity.
An inversion can disappear at most once per letter. -/
def check (colors : List (Fin d)) : Nat → Nat → Nat → Rows (d+1) → Pivots (d+1) → Bool
  | 0, s, _, _, _ => decide (0 < s)
  | k+1, s, mask, b, p =>
    s != 0 && colors.all fun j =>
      mask.testBit j.val ||
      let x := j.castSucc
      let y := j.succ
      let e := swaps b p x y
      let t := nextCount s p x y e
      decide (k < t) ||
        check colors k t (block mask j.val) (advance b x y e) (permute p x y e)

end UnitriangularModularDiameter.Exact.BinaryFlag
