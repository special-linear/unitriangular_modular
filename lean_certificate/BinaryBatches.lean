module

public import BinaryIntervals

/-! # Independent tasks sharing the binary boundary tables -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Intervals

/-- Launch all the checks before waiting for a result. The tasks read
the same tables. Each worker can take another interval as soon as its
current one is finished. -/
@[noinline] def collected (jobs : List (Task Bool)) := jobs.all Task.get

/-- The subintervals of group `j` have indices from `j * count` through
`(j + 1) * count - 1`. No worker needs to wait for another worker. -/
def queue (p : Batch) (n width count j : Nat) : Bool :=
  collected ((List.range count).map fun i =>
    Task.spawn fun _ => part p n width 0 (j * count + i))

end Intervals

namespace Fast

/-- The scan only consults the shared distance array. Marking it as
borrowed avoids taking ownership at each inner bucket. -/
@[noinline] def held (a : @& ByteArray) (keys : @& List Nat) (b : @& Tests) (t : Nat)
    (h u v e r s z w : W) : Bool :=
  byPair11 a 64 h (seek b.upper (Matched.code v z) (Matched.code s w)) ||
    byPair11 a 64 u (seek b.upper (Matched.code e w) (Matched.code r z)) ||
    (let g := frame11 h v r z
     test11 a g 64 0 || promote11 a keys b.long t g)

/-- Collapse the two possible corners to one flag in the low bit. -/
@[inline] def eitherCorner (m : W) := m ||| (m >>> (8 : W))

/-- The high bits supply parity. Check it together with the two
nonempty corner masks before computing the correction at the corner. -/
@[inline] def openPair (p : Bool) (x y : Edge) : W :=
  let parity := ((x.v ^^^ y.v) >>> (8 : W)) ^^^ (if p then (1 : W) else (0 : W))
  parity &&& eitherCorner (compatible x y) &&& eitherCorner (Matched.backMask x y) &&& (1 : W)

@[inline] def check (f : Matched.Action) (h u : W) (p : Bool) (x y : Edge) :=
  openPair p x y == 0 || Matched.check f h u p x y

@[inline] def joinCode (m n : W) := (eraseCorner m).toNat + 256*(eraseCorner n).toNat

def order := Vector.ofFn (n := 65536) fun i =>
  (choicesFor (i.val%256)).flatMap fun j =>
    (choicesFor (i.val/256)).map fun k => j + 8*k

/-- Each column mask is made of four nibbles. With the first four
shifts, changing the third digit of the row has no effect. With the
last four shifts, this change exchanges the two possible corners.
Each half of a tile therefore needs only one byte per vector. -/
structure Small where
  first : ByteArray
  second : ByteArray
  choices : Array Nat
  deriving Inhabited

def reduce (t : Tiles.Tile) : Small :=
  ⟨⟨t.first.map fun x => ((x &&& 15) ||| ((x >>> 4) &&& 240)).toUInt8⟩,
   ⟨t.second.map Nat.toUInt8⟩, t.choices⟩

@[inline] def firstMask (v : UInt8) : W :=
  let x := v.toUInt64
  ((x &&& (15 : W)) ||| ((x &&& (240 : W)) <<< (4 : W))) * 17

@[inline] def secondMask (v : UInt8) : W :=
  let x := v.toUInt64
  (x &&& (15 : W)) * 4097 ||| (x &&& (240 : W)) * 17

@[inline] def mask (p : Small) (c v : W) :=
  firstMask p.first[v.toNat]! &&& secondMask p.second[(v ^^^ c).toNat]!

def smallTiles (t : Nat) :=
  let s := stencil true t
  Array.ofFn (n := panelCount true) fun j =>
    reduce (Tiles.shrink true (panel true s j.val.toUInt64))

def restore (t : Small) : Tiles.Tile :=
  ⟨t.first.data.map (fun v => (firstMask v).toNat),
   t.second.data.map (fun v => (secondMask v).toNat), t.choices⟩

def exactMasks (t : Nat) :=
  let s := stencil true t
  (List.range (panelCount true)).all fun i =>
    let p := Tiles.shrink true (panel true s i.toUInt64)
    let r := restore (reduce p)
    r.first == p.first && r.second == p.second

@[inline] def tinyBuckets (ps : Array Small) (h u : W) :=
  let p := ps[panelIndex true h]!
  let q := ps[panelIndex true u]!
  let c := tail3 true h
  let d := tail3 true u
  p.choices.foldl (fun ds i =>
    let v := i.toUInt64
    let m := mask p c v
    if m == 0 then ds else
      let a := applyCol u v
      let n := mask q d a
      if n == 0 then ds else Stream.put ds v a m n) (Array.replicate 64 [])

@[inline] def smallCombine (f : Matched.Action) (h u : W) (ds : Array (List Nat)) (par : Bool) (x : Edge) :=
  (order.toArray[joinCode x.direct x.back]!).all fun j =>
    ds[j]!.all fun y => check f h u par x (Stream.edge y)

@[inline] def smallRun (ps : Array Small) (f : Matched.Action) (h u r s : W) :=
  let ds := tinyBuckets ps r s
  let p := ps[panelIndex true h]!
  let q := ps[panelIndex true u]!
  let c := tail3 true h
  let d := tail3 true u
  let par := shade (embed h)
  p.choices.all fun i =>
    let v := i.toUInt64
    let m := mask p c v
    m == 0 ||
      let a := applyCol u v
      let n := mask q d a
      n == 0 || smallCombine f h u ds par ⟨v,a,m,n⟩

def smallAt (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) (ps : Array Small)
    (i : Nat) :=
  let h := unpack i.toUInt64
  let r := reflectInner true h
  decide (r < h) ||
    let u := inverse9 h
    let s := reflectInner true u
    decide (u < h) || decide (s < h) || smallRun ps (held a keys b t) h u r s

/-- Build the shared lookup tables once for the whole interval. -/
@[noinline] def cached (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) : Intervals.Batch :=
  ⟨smallAt a keys b t (smallTiles t)⟩

end Fast

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
