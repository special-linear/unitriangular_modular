module

/-! # A search for words with a prescribed corner in dimension six

The colors on the two sides of the middle generator are interleaved
independently. Each side gives two vectors indexed by the middle letters.
Four weighted products then test the entries meeting both sides. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Corner

set_option autoImplicit false

abbrev R (m : Nat) := Fin (m+1)
abbrev Seq (m : Nat) := List (R m)

variable {m : Nat}

/-- All signed strings of exactly the prescribed length. -/
def strings (m : Nat) : Nat → List (Seq m)
  | 0 => [[]]
  | k+1 => (strings m k).flatMap fun w => [1 :: w, (-1) :: w]

/-- Sums over successive suffixes, including the empty suffix. -/
def sums : Seq m → Seq m
  | [] => [0]
  | x :: xs =>
    let l := sums xs
    (x + l.headD 0) :: l

def net (l : Seq m) : R m := (sums l).headD 0

def choices (q : R m) (k : Nat) : List (Seq m) :=
  (strings m k).filter fun l => net l == q

/-- For each letter record how many letters of the adjacent color remain.
The indices therefore decrease weakly. -/
def orders : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, n => (List.range (n+1)).flatMap fun j =>
      (orders k j).map (j :: ·)

def pick (v : Seq m) (g : List Nat) : Seq m :=
  g.map fun i => v.reverse[i]?.getD 0

def times (x y : Seq m) : Seq m := List.zipWith (· * ·) x y

def dot : Seq m → Seq m → R m
  | x::xs, y::ys => x*y + dot xs ys
  | _, _ => 0

/-- The suffix value of the two-letter entry at each gap of the inner color. -/
def pairs (q : R m) (b : Seq m) (k : Nat) : List (Seq m) :=
  let gs := orders b.length k
  (choices q k).flatMap fun a =>
    let v := sums a
    gs.filterMap fun g =>
      let r := sums (times b (pick v g))
      if r.headD 0 = 0 then some r else none

/-- A common inner profile and the compatible outer profiles. -/
structure Side (m : Nat) where
  cost : Nat
  inner : Seq m
  outer : List (Seq m)

def sides (q : R m) (r extra : Nat) (c : Seq m) : List (Side m) :=
  (List.range (extra+1)).flatMap fun i =>
    let gs := orders c.length (r+i)
    (choices q (r+i)).flatMap fun b =>
      let ys := sums b
      let good := gs.filter fun g => dot c (pick ys g) == 0
      (List.range (extra-i+1)).flatMap fun j =>
        let xs := pairs q b (r+j)
        if xs.isEmpty then [] else
          good.map fun g =>
            ⟨i+j, pick ys g, xs.filterMap fun x =>
              let v := pick x g
              if dot c v = 0 then some v else none⟩

/-- A left side is computed in reflection order. Restore the original order
and incorporate the middle signs before testing the four mixed entries. -/
def missing (z : R m) (extra : Nat) (c : Seq m) (ls rs : List (Side m)) : Bool :=
  ls.all fun l =>
    let y := times c l.inner.reverse
    let xs := l.outer.map fun x => times c x.reverse
    rs.all fun r =>
      decide (extra < l.cost + r.cost) || dot y r.inner != 0 ||
      xs.all fun x =>
        dot x r.inner != 0 ||
        r.outer.all fun v => dot y v != 0 || dot x v != z

def check (q z : R m) (r extra : Nat) : Bool :=
  (List.range (extra+1)).all fun i =>
    (choices q (r+i)).all fun c =>
      missing z (extra-i) c (sides q r (extra-i) c.reverse) (sides q r (extra-i) c)

end UnitriangularModularDiameter.Exact.Corner
