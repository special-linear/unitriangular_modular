module

public import BinaryFast

/-! # Two successive column reductions and tests of short prefixes -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

open BinaryBall (size distance generate)

@[inline] def shorter (a : ByteArray) (x : W) (d i : Nat) :=
  decide (distance a (gather (move9 i x)).toNat < d)

def checkLabel (a : ByteArray) (k : Nat) :=
  let d := distance a k
  let x := spread k.toUInt64
  decide (d ≤ 34) &&
    (k == 0 || shorter a x d 0 || shorter a x d 1 || shorter a x d 2 || shorter a x d 3 ||
      shorter a x d 4 || shorter a x d 5 || shorter a x d 6)

def labels (a : ByteArray) : Bool := Slices.all (checkLabel a) 0 size 3

@[inline] def bound9 (a : ByteArray) (x : W) :=
  let p := at9 x
  distance a (gather (p.down.act x)).toNat + p.cost

@[inline] def test9 (a : ByteArray) (x : W) (budget : Nat) :=
  decide (bound9 a x ≤ budget) || decide (bound9 a (flip x) ≤ budget) ||
    let y := inverse9 x
    decide (bound9 a y ≤ budget) || decide (bound9 a (flip y) ≤ budget)

def steps9 := List.finRange 8
def steps10 := List.finRange 9

def solves9 (a : ByteArray) (x : W) (budget : Nat) : Nat → Bool
  | 0 => test9 a x budget
  | depth+1 => test9 a x budget || (decide (0 < budget) &&
      (steps9.any (fun i => solves9 a (move9 i.val x) (budget-1) depth) ||
        let y := flip x
        steps9.any (fun i => solves9 a (move9 i.val y) (budget-1) depth)))

/-- The preceding diameter gives a uniform bound even when the particular
sweep chosen for the residual is inefficient. -/
@[inline] def strip (a : ByteArray) (g : Key) (budget depth : Nat) :=
  let p := at10 g
  decide (43 + p.cost ≤ budget) ||
    (decide (p.cost ≤ budget) && solves9 a (p.down.act g.x) (budget - p.cost) depth)

@[inline] def test (a : ByteArray) (g : Key) (budget depth : Nat) :=
  strip a g budget depth || strip a (mirror g) budget depth ||
    let y := inverse g
    strip a y budget depth || strip a (mirror y) budget depth

def solves (a : ByteArray) (g : Key) (budget : Nat) : Nat → Bool
  | 0 => test a g budget 0
  | depth+1 => test a g budget 0 || (decide (0 < budget) &&
      (steps10.any (fun i => solves a (move g i) (budget-1) depth) ||
        let y := mirror g
        steps10.any (fun i => solves a (move y i) (budget-1) depth)))

@[inline] def same (b g : Key) : Bool :=
  b.x &&& triangle == g.x &&& triangle && b.v &&& 511 == g.v &&& 511

def matchesKey (k : Nat) (g : Key) : Bool :=
  let b := read k
  same b g || same b (mirror g) ||
    let y := inverse g
    same b y || same b (mirror y)

def finish (a : ByteArray) (g : Key) : Bool :=
  test a g 53 0 || test a g 53 1 || solves a g 53 1 ||
    matchesKey 6683514372184 g || solves a g 53 3 || solves a g 53 5

end UnitriangularModularDiameter.Exact.DoubleSweep
