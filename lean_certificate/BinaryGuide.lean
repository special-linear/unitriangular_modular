module

public import BinaryLadder

/-! # Grouping the two-sided lifts by their inverse column -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- Filter a list of left factors by the first row of the inverse.
Among the remaining factors, those with identical inverse columns have
the same last column after multiplication by the right factor. -/
def buckets {P : Type} (column : P → W) (p : P → Bool) (xs : List P) :=
  let ys := xs.filter p
  ((ys.map column).eraseDups).map fun v =>
    (v,ys.filter fun x => column x == v)

def left10 (p : Guide) := inverse (lift p 0)

def keep10 (t i : Nat) (p : Guide) :=
  decide (t ≤ cost10 (turn10 (mirror (left10 p)) i.toUInt64))

abbrev Partition10 := Vector (List (W × List Guide)) 512

def directory10 (t : Nat) :=
  (splits10 t).map fun r =>
    let rows : Partition10 := Vector.ofFn fun i =>
      buckets (fun p => (left10 p).v) (keep10 t i.val) r.2
    (r.1,rows)

def matching10 (ls : List (Guide × Partition10)) (t : Nat) (f : Key → Bool) (b : W) :=
  let a := inverse9 b
  ls.all fun r =>
    let u := lift r.1 a
    let l := r.2.toArray[col10 (mirror u)]!
    l.isEmpty ||
      (let g := inverse u
       l.all fun p => decide (cost10 (turn10 u p.1) < t) ||
         p.2.all fun y => f (apply10 y g))

def left11 (p : Plan) := inverse11 (lift11 p ⟨0,0⟩)

def keep11 (t i : Nat) (p : Plan) :=
  decide (t ≤ cost11 (turn11 (mirror11 (left11 p)) i.toUInt64))

abbrev Partition11 := Vector (List (W × List Plan)) 1024

def directory11 (t : Nat) :=
  (splits11 t).map fun r =>
    let rows : Partition11 := Vector.ofFn fun i =>
      buckets (fun p => (left11 p).w) (keep11 t i.val) r.2
    (r.1,rows)

def matching11 (ls : List (Plan × Partition11)) (t : Nat) (f : Wide → Bool) (b : Key) :=
  let a := inverse b
  ls.all fun r =>
    let u := lift11 r.1 a
    let l := r.2.toArray[last (mirror11 u)]!
    l.isEmpty ||
      (let g := inverse11 u
       l.all fun p => decide (cost11 (turn11 u p.1) < t) ||
         p.2.all fun y => f (apply11 y g))

def up11 (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) :=
  matching11 (directory11 t) t (assess11 a keys b t)

def up10 (a : ByteArray) (f : Key → Bool) (b : Tests) (k d t : Nat) :=
  matching10 (directory10 t) t (assess10 a f b k t d)

/-- Package the function with its partition already computed. -/
structure Higher where
  test : Key → Bool

@[noinline] def higher (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) : Higher :=
  ⟨matching11 (directory11 t) t (assess11 a keys b t)⟩

def families (a : ByteArray) (f : Key → Bool) (b : Tests) (k m d : Nat) (ts : List Nat) :=
  ts.map fun t => require9 a (k-t) m (matching10 (directory10 t) t (assess10 a f b k t d))

def advance (a : ByteArray) (keys : List Nat) (b : Tests)
    (t u m d layers : Nat) (ts : List Nat) :=
  let f := (higher a keys b t).test
  run9 a (66-t-u) layers (families a f b (65-t) m d ts) &&
    upper10Check a f b (65-t) u d layers

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
