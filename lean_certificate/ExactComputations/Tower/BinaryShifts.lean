module

public import BinaryNear

/-! # Two-sided column reductions in characteristic two -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- Last column of a product, given just the last column of its right factor. -/
@[inline] def turn11 (g : Wide) (y : W) :=
  (g.w ^^^ applyCol (g.x &&& triangle) y ^^^
    (((0 : W) - ((y >>> 9) &&& 1)) &&& g.v &&& 511)) &&& 1023

@[inline] def turn10 (g : Key) (y : W) :=
  (g.v ^^^ applyCol (g.x &&& triangle) y) &&& 511

@[inline] def cost11 (x : W) := table11.toArray[x.toNat]!.cost
@[inline] def cost10 (x : W) := table10.toArray[x.toNat]!.cost

/-- Try right factors from the same column table as the left factors. -/
def outside11 (g : Wide) (t : Nat) (ys : List Plan) :=
  ys.all fun p => decide (t ≤ p.cost + cost11 (turn11 g p.col))

def outside10 (g : Key) (t : Nat) (ys : List Guide) :=
  ys.all fun p => decide (t ≤ p.cost + cost10 (turn10 g p.col))

def first11 (t : Nat) :=
  table11.toList.filter fun p => decide (p.cost ≤ t)

def first10 (t : Nat) :=
  table10.toList.filter fun p => decide (p.cost ≤ t)

/-- A list of all two-sided lifts of a prescribed total cost. The
shorter of the two outer words is on the right. -/
def splits11 (t : Nat) :=
  (first11 (t/2)).map fun p =>
    (p,table11.toList.filter fun r => r.cost + p.cost == t)

def splits10 (t : Nat) :=
  (first10 (t/2)).map fun p =>
    (p,table10.toList.filter fun r => r.cost + p.cost == t)

/-- Left action on a matrix with arbitrary final column. -/
@[inline] def apply11 (p : Plan) (g : Wide) :=
  above (p.up.act (front g)) (turn11 (lift11 p ⟨0,0⟩) g.w)

@[inline] def apply10 (p : Guide) (g : Key) : Key :=
  ⟨p.up.act g.x,turn10 (lift p 0) g.v⟩

@[inline] def origin11 (p : Plan) (b : Key) :=
  inverse11 (lift11 p (inverse b))

@[inline] def origin10 (p : Guide) (x : W) :=
  inverse (lift p (inverse9 x))

def combine11 (ls : List (Plan × List Plan)) (f : Wide → Bool) (b : Key) :=
  ls.all fun a =>
    let g := origin11 a.1 b
    a.2.all fun p => f (apply11 p g)

def combine10 (ls : List (Guide × List Guide)) (f : Key → Bool) (x : W) :=
  ls.all fun a =>
    let g := origin10 a.1 x
    a.2.all fun p => f (apply10 p g)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
