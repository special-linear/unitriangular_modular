module

public import BinaryFlagSearch

/-! # Signed pivot search over prime fields

Residues are stored in Fin (m+1). The inverse table is an input whose
correctness is checked independently. The mask tracks forbidden commuting
letters and the list of cuts tracks the outstanding compulsory moves. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PrimeFlag

open BinaryFlag

set_option autoImplicit false

abbrev R (m : Nat) := Fin (m+1)
abbrev Table (m : Nat) := Vector (R m) (m+1)
abbrev Coeff (n m : Nat) := Vector (R m) n
abbrev Basis (n m : Nat) := Vector (Coeff n m) n

variable {n d m : Nat}

@[inline] def sign (neg : Bool) : R m := if neg then -1 else 1

@[inline] def factor (b : Basis n m) (x y : Fin n) (e : R m) : R m :=
  1 + e * b[y.val][x.val]

@[inline] def exchange (p : Pivots n) (x y : Fin n) (z : R m) : Bool :=
  rises p x y || z == 0

/-- Only one column changes outside the two affected rows. -/
def advance (b : Basis n m) (x y : Fin n) (e z u : R m) (sw : Bool) : Basis n m :=
  let f := fun i : Fin n =>
    b[i.val].set y.val (b[i.val][y.val] + e * b[i.val][x.val])
  Vector.ofFn fun i =>
    if i = x then Vector.ofFn fun j => z * (f x)[j.val] - e * (f y)[j.val]
    else if i = y then
      if sw then Vector.ofFn fun j => e * (f x)[j.val]
      else Vector.ofFn fun j => u * (f y)[j.val]
    else f i

def coefficients (a : Coeff n m) (x y : Fin n) (e z u : R m) (sw : Bool) : Coeff n m :=
  Vector.ofFn fun i =>
    if i = x then if sw then -(e * a[y.val]) else z * a[x.val]
    else if i = y then if sw then e * a[x.val] else u * a[y.val]
    else a[i.val]

def marks (a : Coeff n m) : Nat :=
  ((List.finRange n).map fun i => if a[i.val] = 1 ∨ a[i.val] = -1 then 0 else 1).sum

abbrev Cuts (n : Nat) := List (Fin (n/2))

def reserve (n : Nat) (cs : Cuts n) : Nat :=
  (cs.map fun i => if 2*(i.val+1) = n then 2 else 1).sum

def touch (y : Fin n) (cs : Cuts n) : Cuts n :=
  cs.filter fun i => decide (i.val+1 ≠ min y.val (n-y.val))

/-- The mask omits the most recent color. Consecutive letters of that color
are allowed only with matching sign. -/
@[inline] def forbid (mask j : Nat) : Nat :=
  ((2^j - 1) >>> 1) ||| ((mask >>> (j+2)) <<< (j+2))

def check (colors : List (Fin d)) (inv : Table m) :
    Nat → Nat → Nat → Nat → Bool → Cuts (d+1) → Basis (d+1) m →
      Pivots (d+1) → Coeff (d+1) m → Bool
  | 0, s, _, _, _, _, _, _, _ => decide (0 < s)
  | k+1, s, mask, last, neg, cs, b, p, a =>
    decide (2*(k+1) < 2*(s + reserve (d+1) cs) + marks a) ||
    (s != 0 && colors.all fun j =>
      mask.testBit j.val || [false,true].all fun t =>
      (last == j.val && neg != t) ||
      let x := j.castSucc
      let y := j.succ
      let e : R m := sign t
      let z := factor b x y e
      let u := inv[z.val]
      let sw := exchange p x y z
      let count := nextCount s p x y sw
      decide (k < count) ||
        check colors inv k count (forbid mask j.val) j.val t (touch y cs)
          (advance b x y e z u sw) (permute p x y sw) (coefficients a x y e z u sw))

end UnitriangularModularDiameter.Exact.PrimeFlag
