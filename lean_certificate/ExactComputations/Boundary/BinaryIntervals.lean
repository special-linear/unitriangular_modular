module

public import BinaryStream

/-! # Independent intervals in the binary boundary tests -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Intervals

/-- Package the predicate with its precomputed data. Constructing this
value, including its tables, precedes the loop over matrix indices. -/
structure Batch where
  test : Nat → Bool

/-- Multiply by a unit modulo the size of the square to distribute the
different orientations evenly. An interval can be checked in isolation. -/
def part (p : Batch) (n width layers j : Nat) :=
  Slices.all (fun i => p.test ((i * 257) % n)) (j*width) width layers

@[noinline] def lifts (a : ByteArray) (keys : List Nat) (b : Tests)
    (t u m d : Nat) (ts : List Nat) : Batch :=
  let f := (install a keys b t).test
  ⟨batch9 a (offers9 (66-t-u)) (work9 (prepare10 a f b (65-t) m d ts))⟩

@[noinline] def middle (a : ByteArray) (keys : List Nat) (b : Tests) (t u d : Nat) : Batch :=
  ⟨Stream.innerAt a (install a keys b t).test b (65-t) u d (Tiles.cache false u)⟩

@[noinline] def last (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) : Batch :=
  ⟨Stream.outerAt a keys b t (Tiles.cache true t)⟩

end Intervals

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
