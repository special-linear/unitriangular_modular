module

public import BinaryDuo
public import BinaryClimb

/-! # Short joint reductions at every residual level -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- Compare the two unshifted columns before constructing all the other shifts. -/
@[inline] def floor11 (t : Nat) (g : Wide) :=
  decide (t ≤ (at11 g).cost) && decide (t ≤ (at11 (mirror11 g)).cost) &&
    (let b := inverse11 g
     decide (t ≤ (at11 b).cost) && decide (t ≤ (at11 (mirror11 b)).cost))

@[inline] def floor10 (t : Nat) (g : Key) :=
  decide (t ≤ (at10 g).cost) && min10 g t

structure Tests where
  lower : Atlas 512
  upper : Atlas 1024
  short : List Guide
  long : List Plan

def suite (t u h l r s : Nat) : Tests :=
  ⟨atlas10 t r,atlas11 u s,first10 h,first11 l⟩

def assess11 (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) (g : Wide) :=
  !floor11 t g || double11 a b.upper 64 g || test11 a g 64 0 ||
    promote11 a keys b.long t g

def assess10 (a : ByteArray) (f : Key → Bool) (b : Tests) (k t d : Nat) (g : Key) :=
  !floor10 t g || double10 a b.lower (k-1) g || test a g (k-1) 0 ||
    promote10 a f b.short k t d g

def lifts11 (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) :=
  combine11 (splits11 t) (assess11 a keys b t)

def lifts10 (a : ByteArray) (f : Key → Bool) (b : Tests) (k d t : Nat) :=
  combine10 (splits10 t) (assess10 a f b k t d)

def requests (a : ByteArray) (f : Key → Bool) (b : Tests) (k m d : Nat) (ts : List Nat) :=
  ts.map fun t => require9 a (k-t) m (lifts10 a f b k d t)

def enclose10 (a : ByteArray) (f : Key → Bool) (b : Tests) (k t d : Nat) (g : Key) :=
  decide (k%2 = 1) != shade g || assess10 a f b k t d g

def enclose11 (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) (g : Wide) :=
  !parity11 g || assess11 a keys b t g

def upper10Check (a : ByteArray) (f : Key → Bool) (b : Tests) (k t d layers : Nat) :=
  exhaust false t layers fun h v r z => enclose10 a f b k t d (frame10 h v r z)

def upper11Check (a : ByteArray) (keys : List Nat) (b : Tests) (t layers : Nat) :=
  exhaust true t layers fun h v r z => enclose11 a keys b t (frame11 h v r z)

/-- The target list is read separately from the words establishing its bounds. -/
def keys11 : List Nat :=
  ((include_str "ExactDiameters/certificates/Products.txt").splitOn "\n").filterMap fun line => do
    guard (line.startsWith "11 2 ")
    let _ :: _ :: key :: _ := line.trimAscii.toString.splitOn " " | none
    key.toNat?

/-- One complete outside cost. The first test uses size-nine residuals.
The second compares the remaining pairs of boundaries directly. -/
def rung (a : ByteArray) (keys : List Nat) (b : Tests)
    (t u m d layers : Nat) (ts : List Nat) :=
  let f := lifts11 a keys b t
  run9 a (66-t-u) layers (requests a f b (65-t) m d ts) &&
    upper10Check a f b (65-t) u d layers

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
