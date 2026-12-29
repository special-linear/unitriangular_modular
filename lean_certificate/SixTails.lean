module

public import SixResidues

/-! # Compact upper tails in size six modulo six

The masks at levels twenty through twenty-four record entries where the
layer has not supplied a short word. Every such entry is available to
the next lift, with every possible diagonal sign. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Chinese

set_option autoImplicit false

variable {c : Classes}

structure Stock (c : Classes) where
  a20 : Layer c
  a21 : Layer c
  a22 : Layer c
  a23 : Layer c
  a24 : Layer c
  done : Bool

@[noinline] def stock (c : Classes) : Stock c :=
  let e := edges c
  let a := layer c e 20
  let x := holes a
  let b := step e a
  let y := holes b
  let d := step e b
  let z := holes d
  let f := step e d
  let w := holes f
  let g := step e f
  ⟨x,y,z,w,holes g,closed (step e g)⟩

@[inline] def missing (a : Stock c) (k : Nat) :=
  if k == 20 then a.a20 else if k == 21 then a.a21 else
  if k == 22 then a.a22 else if k == 23 then a.a23 else a.a24

def within (a : Stock c) (d : Nat) (g : M) :=
  let b := binary g
  let k := d - ((d+parity b)%2)
  decide (25 ≤ k) || (decide (20 ≤ k) &&
    !(atN (missing a k) (addr c (ternary g))).testBit (indexB b))

def scanBits (f : Nat → Bool) (start : Nat) : Nat → Mask → Bool
  | 0, z => z == 0
  | n+1, z =>
    z == 0 ||
    (let i := select z
     f (start+i) && scanBits f start n (z &&& ~~~((1 : Mask) <<< i.toUInt64)))

def scanSet (f : Nat → Bool) (z : Nat) :=
  z == 0 || every (fun j => scanBits f (64*j) 64 (z >>> (64*j)).toUInt64) 256

def signed (test : M → Bool) (g : M) :=
  (List.range 32).all fun s => test (flip s g)

def checkRow (a : Stock c) (k : Nat) (test : M → Bool) (i : Nat) :=
  let t := rep c i
  scanSet (fun j => signed test (pair t (recover (k%2) j))) (atN (missing a k) i)

/-- The upper level for the opposite parity is one larger. -/
def checkTail (a : Stock c) (k depth : Nat) (test : M → Bool) :=
  k == 25 || Slices.all (checkRow a k test) 0 c.reps.size depth

def checkBoth (a : Stock c) (k depth : Nat) (test : M → Bool) :=
  checkTail a k depth test && checkTail a (k+1) depth test

end UnitriangularModularDiameter.Exact.FoldedSix.Chinese
