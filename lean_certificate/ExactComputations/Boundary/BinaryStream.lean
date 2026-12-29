module

public import BinaryInside

/-! # Scanning both orientations with packed boundary data -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Stream

open Tiles (Tile cache)
open Matched (Action)

variable (wide : Bool)

/-- Two short vectors and the two sixteen-bit masks fit in a single
machine word. Only the low three digits of each vector address a bucket. -/
@[inline] def pack (v a x y : W) :=
  ((v &&& (511 : W)) ||| ((a &&& (511 : W)) <<< (9 : W)) |||
    ((x &&& (65535 : W)) <<< (18 : W)) ||| ((y &&& (65535 : W)) <<< (34 : W))).toNat

@[inline] def edge (i : Nat) : Edge :=
  let v := i.toUInt64
  ⟨v &&& 511, (v >>> 9) &&& 511, (v >>> 18) &&& 65535, (v >>> 34) &&& 65535⟩

@[inline] def place (v a : W) := ((v &&& (7 : W)) ||| ((a &&& (7 : W)) <<< (3 : W))).toNat

@[inline] def put (ds : Array (List Nat)) (v a m n : W) :=
  ds.modify (place v a) (pack v a m n :: ·)

/-- Compute just the row buckets, then consume the candidate columns
one at a time without retaining them. -/
@[inline] def buckets (ps : Array Tile) (h u : W) :=
  let p := ps[panelIndex wide h]!
  let q := ps[panelIndex wide u]!
  let c := tail3 wide h
  let d := tail3 wide u
  p.choices.foldl (fun ds i =>
    let v := i.toUInt64
    let m := Tiles.mask p c v
    if m == 0 then ds else
      let a := applyCol u v
      let n := Tiles.mask q d a
      if n == 0 then ds else put ds v a m n) (Array.replicate 64 [])

@[inline] def combine (target : Bool) (f : Action) (h u : W)
    (ds : Array (List Nat)) (x : Edge) :=
  let par := shade (embed h)
  (options x.direct).all fun i => (options x.back).all fun j =>
    ds[i+8*j]!.all fun y =>
      if wide then Matched.check f h u par x (edge y)
      else InnerMatch.check target f h u par x (edge y)

@[inline] def run (target : Bool) (ps : Array Tile) (f : Action) (h u r s : W) :=
  let ds := buckets wide ps r s
  let p := ps[panelIndex wide h]!
  let q := ps[panelIndex wide u]!
  let c := tail3 wide h
  let d := tail3 wide u
  p.choices.all fun i =>
    let v := i.toUInt64
    let m := Tiles.mask p c v
    m == 0 ||
      let a := applyCol u v
      let n := Tiles.mask q d a
      n == 0 || combine wide target f h u ds ⟨v,a,m,n⟩

@[inline] def scan (target : Bool) (ps : Array Tile) (f : Action) (i : Nat) :=
  let h := unpack i.toUInt64
  let r := reflectInner wide h
  decide (r < h) ||
    let u := inverse9 h
    let s := reflectInner wide u
    decide (u < h) || decide (s < h) || run wide target ps f h u r s

def outerAt (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) (ps : Array Tile) (i : Nat) :=
  scan true true ps (Matched.assess a keys b t) i

def innerAt (a : ByteArray) (f : Key → Bool) (b : Tests) (k t d : Nat) (ps : Array Tile) (i : Nat) :=
  scan false (decide (k % 2 = 1)) ps (InnerMatch.assess a f b k t d) i

def outer (a : ByteArray) (keys : List Nat) (b : Tests) (t layers : Nat) :=
  Slices.all (outerAt a keys b t (cache true t)) 0 (2 ^ dim true) layers

def inner (a : ByteArray) (f : Key → Bool) (b : Tests) (k t d layers : Nat) :=
  Slices.all (innerAt a f b k t d (cache false t)) 0 (2 ^ dim false) layers

def advance (a : ByteArray) (keys : List Nat) (b : Tests)
    (t u m d layers : Nat) (ts : List Nat) :=
  let f := (install a keys b t).test
  run9 a (66-t-u) layers (prepare10 a f b (65-t) m d ts) &&
    inner a f b (65-t) u d layers

end Stream

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
