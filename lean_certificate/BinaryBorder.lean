module

public import BinaryRungs

/-! # Coordinates on the middle square and the two boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- Middle squares of sizes nine and eight have the same packing.
The smaller square leaves its high byte empty. -/
@[inline] def interiorMask (large : Bool) : W :=
  if large then triangle else 0x007f3f1f0f070301

@[inline] def radius (large : Bool) : W := if large then 511 else 255
@[inline] def count (large : Bool) : Nat := if large then 512 else 256
@[inline] def dim (large : Bool) : Nat := if large then 36 else 28
@[inline] def unpack (t : W) := spread t ||| ((t >>> (28 : W)) <<< (56 : W))

@[inline] def inner11 (g : Wide) :=
  ((g.x >>> (9 : W)) &&& (0x007f3f1f0f070301 : W)) ||| ((g.v >>> (1 : W)) <<< (56 : W))
@[inline] def inner10 (g : Key) := (g.x >>> (9 : W)) &&& (0x007f3f1f0f070301 : W)

@[inline] def wall11 (g : Wide) := (g.w >>> (1 : W)) &&& (511 : W)
@[inline] def wall10 (g : Key) := (g.v >>> (1 : W)) &&& (255 : W)

/-- The row is read in reverse, so the two boundary vectors are
exchanged by reflection. The corner is stored separately. -/
@[inline] def frame11 (h v r z : W) : Wide :=
  ⟨((h &&& (0x007f3f1f0f070301 : W)) <<< (9 : W)) ||| flip ((r >>> (1 : W)) <<< (56 : W)),
    ((h >>> (56 : W)) <<< (1 : W)) ||| (r &&& (1 : W)), (v <<< (1 : W)) ||| z⟩

@[inline] def frame10 (h v r z : W) : Key :=
  ⟨((h &&& (0x007f3f1f0f070301 : W)) <<< (9 : W)) ||| flip (r <<< (56 : W)), (v <<< (1 : W)) ||| z⟩

@[inline] def reflectInner (large : Bool) (x : W) :=
  if large then flip x else flip x >>> (9 : W)

/-- Contributions of the nearest three columns of the middle square,
including their diagonal ones. -/
@[inline] def tail1 (large : Bool) (h : W) :=
  if large then (h >>> (56 : W)) ||| (256 : W) else ((h >>> (48 : W)) &&& (127 : W)) ||| (128 : W)

@[inline] def tail2 (large : Bool) (h : W) :=
  if large then ((h >>> (48 : W)) &&& (127 : W)) ||| (128 : W) else ((h >>> (40 : W)) &&& (63 : W)) ||| (64 : W)

@[inline] def tail3 (large : Bool) (h : W) :=
  if large then ((h >>> (40 : W)) &&& (63 : W)) ||| (64 : W) else ((h >>> (32 : W)) &&& (31 : W)) ||| (32 : W)

@[inline] def offset (large : Bool) (i : W) :=
  let v := ((i &&& (1 : W)) <<< (2 : W)) ||| (i &&& (2 : W)) ||| ((i >>> (2 : W)) &&& (1 : W))
  if large then v <<< (7 : W) else v <<< (6 : W)

@[inline] def mixBit (u : W) := (u ^^^ (u >>> (1 : W)) ^^^ (u >>> (2 : W))) &&& (1 : W)

@[inline] def addTail (x a b c i : W) :=
  x ^^^ (((0 : W) - (i &&& (1 : W))) &&& a) ^^^
    (((0 : W) - ((i >>> (1 : W)) &&& (1 : W))) &&& b) ^^^
    (((0 : W) - ((i >>> (2 : W)) &&& (1 : W))) &&& c)

@[inline] def turned (large : Bool) (h v r z i : W) :=
  let x := addTail v (tail1 large h) (tail2 large h) (tail3 large h) i
  (x <<< (1 : W)) ||| (z ^^^ mixBit (r &&& i))

@[inline] def getCost (large : Bool) (x : W) := if large then cost11 x else cost10 x

/-- A boundary meets the length requirement after every shift in
the three positions nearest the diagonal. -/
def limited (large : Bool) (t : Nat) (h v r z : W) :=
  (List.finRange 8).all fun i =>
    decide (t ≤ getCost large (offset large i.val.toUInt64) +
      getCost large (turned large h v r z i.val.toUInt64))

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
