module

public import SixPacked

/-! # Building distance labels in five bits per element -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed.Thin

set_option autoImplicit false

/- A nibble records either the distance plus one, for distances through
eleven, or the excess over eleven. A separate bit distinguishes these
two ranges. The small range is complete before the large range starts.
Only the validity check below is needed for the distance bounds. -/

variable {q : Nat}

@[inline] def field (z : ByteArray) (i : Nat) : UInt8 :=
  (z[i/2]! >>> ((i%2).toUInt8 <<< 2)) &&& 15

@[inline] def writeField (z : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  let j := i/2
  let k := (i%2).toUInt8 <<< 2
  z.set! j ((z[j]! &&& ~~~((15 : UInt8) <<< k)) ||| (v <<< k))

@[inline] def markNew (z : ByteArray) (i : Nat) (v : UInt8) :=
  if field z i == 0 then writeField z i v else z

@[inline] def small (flags : ByteArray) (i : Nat) : Bool :=
  flags[i/8]! &&& ((1 : UInt8) <<< (i%8).toUInt8) != 0

@[inline] def markPair (v : UInt8) : UInt8 :=
  (if v &&& 15 != 0 then 1 else 0) ||| (if v &&& 240 != 0 then 2 else 0)

def flagsOf (z : ByteArray) : ByteArray := Id.run do
  let n := (z.size+3)/4
  let mut a := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    let j := 4*i
    let read := fun k => if k < z.size then markPair z[k]! else 0
    a := a.push (read j ||| (read (j+1) <<< 2) ||| (read (j+2) <<< 4) ||| (read (j+3) <<< 6))
  return a

/-- All assignments arise from the same moves and sign changes as on
the five-row square. Zero is reserved for unvisited entries. -/
def layer (c : Chart) (t : Array Route) (flags : ByteArray)
    (start : ByteArray) (d : Nat) : ByteArray := Id.run do
  let mut z := start
  let before := decide (d ≤ 11)
  let code := (if before then d+1 else d-11).toUInt8
  let value := (if d < 11 then d+2 else d-10).toUInt8
  for i in [0:c.reps.size] do
    let r := t[i]!
    let off := i*c.rows.size
    if !r.symmetries.isEmpty then
      for j in [0:c.rows.size] do
        let k := off+j
        if field z k == code && (before || !small flags k) then
          for m in r.symmetries do
            z := writeField z (off+m[j]!) code
    if d < 26 then
      for j in [0:c.rows.size] do
        let k := off+j
        if field z k == code && (before || !small flags k) then
          z := markNew z (off+r.plus[j]!) value
          z := markNew z (off+r.minus[j]!) value
          for v in r.targets do z := markNew z (v.1+v.2[j]!) value
  return z

/-- Finish the sign classes at distance eleven before reading the flag
bits. This last round does not advance to the next distance. -/
def completeSmall (c : Chart) (t : Array Route) (start : ByteArray) : ByteArray := Id.run do
  let mut z := start
  for i in [0:c.reps.size] do
    let r := t[i]!
    let off := i*c.rows.size
    if !r.symmetries.isEmpty then
      for j in [0:c.rows.size] do
        if field z (off+j) == 12 then
          for m in r.symmetries do z := writeField z (off+m[j]!) 12
  return z

@[noinline] def generate (q : Nat) (c : Chart) : ByteArray × ByteArray := Id.run do
  let t := routes q c
  let mut z := (emptyBytes ((c.reps.size*c.rows.size+1)/2)).set! 0 1
  for d in [0:11] do z := layer c t ByteArray.empty z d
  z := completeSmall c t z
  let f := flagsOf z
  for d in [11:27] do z := layer c t f z d
  return (z,f)

@[inline] def label (z flags : ByteArray) (i : Nat) : Nat :=
  if i < z.size*2 then
    let n := upper z i
    if small flags i then min 11 (n-12) else n
  else 0

@[inline] def less (c : Chart) (z flags : ByteArray) (b : E q) (d : Nat) :=
  decide (label z flags (index c (block b) (row b)) < d)

@[inline] def stepDown (c : Chart) (z flags : ByteArray) (b : E q) (d : Nat) (i : Color) :=
  less c z flags (left b 1 i) d || less c z flags (left b (-1) i) d

def witness (q : Nat) (c : Chart) (z flags : ByteArray) (cap i j : Nat) : Bool :=
  let b := join q c.reps[i]! c.rows[j]!
  let d := label z flags (i*c.rows.size+j)
  decide (d ≤ cap) && ((block b == 0 && row b == 0) ||
    stepDown c z flags b d 0 || stepDown c z flags b d 1 ||
    stepDown c z flags b d 2 || stepDown c z flags b d 3)

def validated (q : Nat) (c : Chart) (z flags : ByteArray) (cap : Nat) :=
  chartOK q c && every (fun i => every (witness q c z flags cap i) c.rows.size) c.reps.size

/-- Once all decreasing edges have been checked, forget the distinction
between distances from zero to eleven. The second pass needs only four
bits, and can operate on the original byte array. -/
def clean (flags : ByteArray) (i : Nat) (b : UInt8) :=
  let lo := if small flags (2*i) then 0 else b.toNat % 16
  let hi := if small flags (2*i+1) then 0 else b.toNat / 16
  (lo + hi*16).toUInt8

def compactAt (flags : ByteArray) : Nat → ByteArray → ByteArray
  | 0, z => z
  | i+1, z => compactAt flags i (z.set! i (clean flags i z[i]!))

@[noinline] def check (q cap target radius split undo : Nat) (keys : List Nat)
    (ts : List (Nat × Nat)) :=
  let c := chart q
  let (z,f) := generate q c
  validated q c z f cap &&
    verify q target radius split undo keys ts c (compactAt f z.size z)

end UnitriangularModularDiameter.Exact.FoldedSix.Packed.Thin
