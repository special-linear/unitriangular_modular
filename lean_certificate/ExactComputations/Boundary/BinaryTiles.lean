module

public import BinaryLadder

/-! # Small masks for the repeated boundary scan -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Tiles

/-- All entries are at most sixteen bits. Storing their natural values
allows each entry to occupy one array slot, without a separate object. -/
structure Tile where
  first : Array Nat
  second : Array Nat
  choices : Array Nat
  deriving Inhabited

variable (large : Bool)

def shrink (p : Panel large) : Tile :=
  ⟨p.first.toArray.map UInt64.toNat,p.second.toArray.map UInt64.toNat,p.choices.toArray⟩

def cache (t : Nat) :=
  let s := stencil large t
  Array.ofFn (n := panelCount large) fun j =>
    shrink large (panel large s j.val.toUInt64)

@[inline] def mask (p : Tile) (c v : W) :=
  p.first[v.toNat]!.toUInt64 &&& p.second[(v ^^^ c).toNat]!.toUInt64

@[inline] def select (ps : Array Tile) (h u : W) :=
  let p := ps[panelIndex large h]!
  let q := ps[panelIndex large u]!
  let c := tail3 large h
  let d := tail3 large u
  p.choices.foldl (fun (l : List Edge) i =>
    let x := i.toUInt64
    let m := mask p c x
    if m == 0 then l else
      let y := applyCol u x
      let n := mask q d y
      if n == 0 then l else Edge.mk x y m n :: l) []

def scan (ps : Array Tile) (f : W → W → W → W → Bool) (i : Nat) :=
  let h := unpack i.toUInt64
  let r := reflectInner large h
  decide (r < h) ||
    let u := inverse9 h
    let s := reflectInner large u
    decide (u < h) || decide (s < h) ||
      cross (f h) (select large ps h u) (select large ps r s)

def upper (a : ByteArray) (keys : List Nat) (b : Tests) (t layers : Nat) :=
  Slices.all (scan true (cache true t)
    (fun h v r z => enclose11 a keys b t (frame11 h v r z))) 0 (2 ^ dim true) layers

end Tiles

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
