module

public import BinaryMatch
public import BinaryChoices

/-! # Matching the boundary of the residual in size ten -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace InnerMatch

open Matched (code backMask Action)

@[inline] def correction (v b : W) := Matched.correction (v <<< (1 : W)) b



def assess (a : ByteArray) (f : Key → Bool) (b : Tests) (k t d : Nat) : Action :=
  fun h u v e r s z w =>
    byPair10 a (k-1) h (seek b.lower (code v z) (code s w)) ||
      byPair10 a (k-1) u (seek b.lower (code e w) (code r z)) ||
      (let g := frame10 h v r z
       test a g (k-1) 0 || promote10 a f b.short k t d g)

@[inline] def parity (p : Bool) (x y : Edge) := p ^^ bit x.v 7 ^^ bit y.v 7

@[inline] def check (target : Bool) (f : Action) (h u : W) (p : Bool) (x y : Edge) :=
  parity p x y != target || backMask x y == 0 || compatible x y == 0 ||
    let l := correction x.v y.a
    let pass := fun z =>
      let w := z ^^^ l
      compatible x y &&& ((1 : W) <<< (z <<< (3 : W))) == 0 ||
        backMask x y &&& ((1 : W) <<< (w <<< (3 : W))) == 0 ||
          f h u x.v x.a y.v y.a z w
    pass 0 && pass 1

def meet (target : Bool) (f : Action) (h u : W) (xs ys : List Edge) :=
  let a := table ys
  let p := shade (embed h)
  xs.all fun x =>
    (options x.direct).all fun i => (options x.back).all fun j =>
      a[i+8*j]!.all (check target f h u p x)

def scan (target : Bool) (ps : Array Tiles.Tile) (f : Action) (i : Nat) :=
  let h := unpack i.toUInt64
  let r := reflectInner false h
  decide (r < h) ||
    let u := inverse9 h
    let s := reflectInner false u
    decide (u < h) || decide (s < h) ||
      meet target f h u (Tiles.select false ps h u) (Tiles.select false ps r s)

def upper (a : ByteArray) (f : Key → Bool) (b : Tests) (k t d layers : Nat) :=
  Slices.all (scan (decide (k % 2 = 1)) (Tiles.cache false t) (assess a f b k t d))
    0 (2 ^ dim false) layers

def advance (a : ByteArray) (keys : List Nat) (b : Tests)
    (t u m d layers : Nat) (ts : List Nat) :=
  let f := (install a keys b t).test
  run9 a (66-t-u) layers (prepare10 a f b (65-t) m d ts) &&
    upper a f b (65-t) u d layers

end InnerMatch

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
