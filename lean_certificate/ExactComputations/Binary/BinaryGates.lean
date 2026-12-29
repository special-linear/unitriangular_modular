module

public import BinaryStrips

/-! # Exhaustion of two consecutive binary lifts

The cost of each chosen column is minimal among the four orientations
at that step. All four orientations of the intermediate block are
restored before the final lift. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

open BinaryBall (size distance)

@[inline] def min9 (x : W) (s : Nat) :=
  decide (s ≤ (at9 (flip x)).cost) &&
    let y := inverse9 x
    decide (s ≤ (at9 y).cost) && decide (s ≤ (at9 (flip y)).cost)

@[inline] def min10 (g : Key) (t : Nat) :=
  decide (t ≤ (at10 (mirror g)).cost) &&
    let y := inverse g
    decide (t ≤ (at10 y).cost) && decide (t ≤ (at10 (mirror y)).cost)

def columns9 : Vector (List Guide) 35 := Vector.ofFn fun d =>
  (table9.toList.filter fun p => decide (37 ≤ d.val + p.cost))

def columns10 : Vector (List Guide) 18 := Vector.ofFn fun t =>
  (table10.toList.filter fun p => p.cost == t.val)

def levels : Vector (List Nat) 50 := Vector.ofFn fun b =>
  ([11,12,13,14,15,16,17].filter fun t => decide (54 ≤ b.val + t))

@[inline] def inspect (a : ByteArray) (x : W) (t : Nat) (p : Guide) : Bool :=
  let g := lift p x
  shade g || !min10 g t || finish a g

def extend (a : ByteArray) (x : W) (t : Nat) : Bool :=
  let ps := columns10.toArray[t]!
  ps.all (inspect a x t) && ps.all (inspect a (flip x) t) &&
    let y := inverse9 x
    ps.all (inspect a y t) && ps.all (inspect a (flip y) t)

@[inline] def level (a : ByteArray) (x : W) (t : Nat) :=
  (decide (t % 2 = 1) != shade (embed x)) ||
    solves9 a x (53 - t) (if t < 16 then 1 else 0) || extend a x t

@[inline] def middle (a : ByteArray) (y : W) (d : Nat) (p : Guide) :=
  let x := p.up.act y
  !min9 x p.cost || levels.toArray[d + p.cost]!.all (level a x)

def block (a : ByteArray) (i : Nat) :=
  let d := distance a i
  columns9.toArray[d]!.all (middle a (spread i.toUInt64) d)

def check (a : ByteArray) (jobs : Nat) : Bool :=
  Slices.all (block a) 0 size jobs

end UnitriangularModularDiameter.Exact.DoubleSweep
