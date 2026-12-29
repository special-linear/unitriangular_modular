module

public import BinaryShifts

/-! # Checking a family of two-sided column bounds with one pass over the smaller square -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open BinaryBall (size distance)

@[inline] def reveal9 (f : W → Bool) (x : W) :=
  f x && f (flip x) && (let y := inverse9 x; f y && f (flip y))

@[inline] def reveal10 (f : Key → Bool) (x : Key) :=
  f x && f (mirror x) && (let y := inverse x; f y && f (mirror y))

/-- The order of the four tests minimizes the work on a rejected pair. -/
@[inline] def shift11 (ys : List Plan) (t : Nat) (g : Wide) :=
  outside11 g t ys && outside11 (mirror11 g) t ys &&
    (let y := inverse11 g
     outside11 y t ys && outside11 (mirror11 y) t ys)

@[inline] def shift10 (ys : List Guide) (t : Nat) (g : Key) :=
  outside10 g t ys && outside10 (mirror g) t ys &&
    (let y := inverse g
     outside10 y t ys && outside10 (mirror y) t ys)

def promote11 (a : ByteArray) (keys : List Nat) (ys : List Plan) (t : Nat) (g : Wide) :=
  !shift11 ys t g || finish11 a keys g

def promote10 (a : ByteArray) (f : Key → Bool) (ys : List Guide) (k t depth : Nat) (g : Key) :=
  !shift10 ys t g || solves a g (k-1) depth || reveal10 f g

def next11 (a : ByteArray) (keys : List Nat) (limit t : Nat) :=
  combine11 (splits11 t) (promote11 a keys (first11 limit) t)

def next10 (a : ByteArray) (f : Key → Bool) (k limit depth t : Nat) :=
  combine10 (splits10 t) (promote10 a f (first10 limit) k t depth)

abbrev Request := Nat × (W → Bool)

def group9 (a : ByteArray) (k depth : Nat) (f : W → Bool) (x : W) :=
  solves9 a x (k-1) depth || reveal9 f x

def row9 (xs : List Request) (b : Nat) :=
  xs.filter fun s => decide (s.1 ≤ b)

def work9 (xs : List Request) :=
  Vector.ofFn (n := 50) fun i => row9 xs i.val

def offers9 (base : Nat) :=
  Vector.ofFn (n := 35) fun i =>
    table9.toList.filter fun p => decide (base ≤ i.val + p.cost)

@[inline] def act9 (rows : Vector (List Request) 50) (x : W) (d : Nat) (p : Guide) :=
  let tests := rows.toArray[d+p.cost]!
  tests.isEmpty ||
    (let y := p.up.act x
     !min9 y p.cost ||
       (let odd := shade (embed y)
        tests.all fun s => decide (s.1 % 2 = 1) != odd || s.2 y))

def batch9 (a : ByteArray) (ps : Vector (List Guide) 35)
    (rows : Vector (List Request) 50) (i : Nat) :=
  let d := distance a i
  ps.toArray[d]!.all (act9 rows (spread i.toUInt64) d)

def run9 (a : ByteArray) (base depth : Nat) (xs : List Request) :=
  Slices.all (batch9 a (offers9 base) (work9 xs)) 0 size depth

def require9 (a : ByteArray) (k layers : Nat) (f : W → Bool) : Request :=
  (k,group9 a k layers f)

def bridge (a : ByteArray) (f : Key → Bool) (k h m d : Nat) (ts : List Nat) :=
  ts.map fun t => require9 a (k-t) m (next10 a f k h d t)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
