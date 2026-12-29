module

public import BinaryTiles

/-! # Matching both corners before examining a middle-square product -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Matched

/-- Reverse the low nine bits. The two boundary vectors are read
from opposite ends. -/
@[inline] def reverseNine (x : W) :=
  let a := ((x &&& (85 : W)) <<< (1 : W)) ||| ((x >>> (1 : W)) &&& (85 : W))
  let b := ((a &&& (51 : W)) <<< (2 : W)) ||| ((a >>> (2 : W)) &&& (51 : W))
  let c := ((b &&& (15 : W)) <<< (4 : W)) ||| (b >>> (4 : W))
  (c <<< (1 : W)) ||| ((x >>> (8 : W)) &&& (1 : W))

/-- The top-right entry of the product with the inverse fixes the sum
of the two top-right entries. -/
@[inline] def correction (v b : W) :=
  let x := v &&& reverseNine b
  let t := x ^^^ (x >>> (4 : W))
  (((27030 : W) >>> (t &&& (15 : W))) ^^^ (x >>> (8 : W))) &&& (1 : W)

@[inline] def code (v z : W) := ((v <<< (1 : W)) ||| z).toNat

abbrev Action := W → W → W → W → W → W → W → W → Bool

/-- The joint tests only depend on the middle square, its inverse,
the two boundary vectors and their images, and the two corner bits. -/
def assess (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) : Action :=
  fun h u v e r s z w =>
    byPair11 a 64 h (seek b.upper (code v z) (code s w)) ||
      byPair11 a 64 u (seek b.upper (code e w) (code r z)) ||
      (let g := frame11 h v r z
       test11 a g 64 0 || promote11 a keys b.long t g)

@[inline] def backMask (x y : Edge) :=
  ((x.back >>> (y.a &&& (7 : W))) &&& (y.back >>> (x.a &&& (7 : W)))) &&& (257 : W)

@[inline] def parity (p : Bool) (x y : Edge) := p ^^ bit x.v 8 ^^ bit y.v 8

@[inline] def check (f : Action) (h u : W) (p : Bool) (x y : Edge) :=
  !parity p x y || backMask x y == 0 || compatible x y == 0 ||
    let l := correction x.v y.a
    let pass := fun z =>
      let w := z ^^^ l
      compatible x y &&& ((1 : W) <<< (z <<< (3 : W))) == 0 ||
        backMask x y &&& ((1 : W) <<< (w <<< (3 : W))) == 0 ||
          f h u x.v x.a y.v y.a z w
    pass 0 && pass 1

def meet (f : Action) (h u : W) (xs ys : List Edge) :=
  let a := table ys
  let p := shade (embed h)
  xs.all fun x =>
    (options x.direct).all fun i => (options x.back).all fun j =>
      a[i+8*j]!.all (check f h u p x)

def scan (ps : Array Tiles.Tile) (f : Action) (i : Nat) :=
  let h := unpack i.toUInt64
  let r := reflectInner true h
  decide (r < h) ||
    let u := inverse9 h
    let s := reflectInner true u
    decide (u < h) || decide (s < h) ||
      meet f h u (Tiles.select true ps h u) (Tiles.select true ps r s)

def upper (a : ByteArray) (keys : List Nat) (b : Tests) (t layers : Nat) :=
  Slices.all (scan (Tiles.cache true t) (assess a keys b t)) 0 (2 ^ dim true) layers

end Matched

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
