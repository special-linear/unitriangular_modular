module

public import BinaryBorder

/-! # Clearing the column and the first inverse row by a common word -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

/-- The two columns belong to the matrix and its reflected inverse.
One letter gives a move at reflected positions. Both copies retain
their corner, so no relation between the two corners is assumed. -/
def pairIndex (n x y : Nat) := x + (y <<< n)

@[inline] def toggle (n i x : Nat) :=
  x ^^^ ((((x ||| (1 <<< n)) >>> 1) &&& (1 <<< i)))

@[inline] def pairStep (n i j : Nat) :=
  let x := j &&& ((1 <<< n)-1)
  let y := j >>> n
  pairIndex n (toggle n i x) (toggle n (n-1-i) y)

/-- The graph provides suggestions only. Every word used in a bound
is checked on both columns and on the middle square. -/
def diagram (n : Nat) : ByteArray := Id.run do
  let size := 1 <<< (2*n)
  let mut labels := ByteArray.emptyWithCapacity size
  for _ in [0:size] do labels := labels.push 255
  labels := labels.set! 0 0
  let mut frontier := #[0]
  for d in [1:39] do
    let mut next := #[]
    for j in frontier do
      for i in [0:n] do
        let a := pairStep n i j
        if labels[a]! == 255 then
          labels := labels.set! a d.toUInt8
          next := next.push a
    if next.isEmpty then break
    frontier := next
  return labels

def line (n : Nat) (a : ByteArray) (start seed : Nat) : List (Fin n) := Id.run do
  let mut j := start
  let mut l := []
  let mut key := seed
  for _ in [0:38] do
    if j == 0 then break
    let d := a[j]!
    if d == 255 then break
    let mut moves := #[]
    for i in [0:n] do
      let k := pairStep n i j
      if a[k]! < d then moves := moves.push (i,k)
    if moves.isEmpty then break
    let (i,k) := moves[key % moves.size]!
    if h : i < n then l := ⟨i,h⟩ :: l
    j := k
    if seed != 0 then key := (key*48271 + 17) % 2147483647
  return l.reverse

/-- Drop the two end letters. They leave the interior unchanged. -/
def project (n i : Nat) : Option (Fin 9) :=
  if 0 < i ∧ i+1 < n then some (Fin.ofNat 9 (i-1)) else none

def middlePath {n : Nat} (w : List (Fin n)) : Path :=
  w.filterMap fun i => project n i.val

structure Cut where
  cost : Nat
  action : Sweep

def form {n : Nat} (w : List (Fin n)) : Cut :=
  ⟨w.length,compile (middlePath w)⟩

def works11 (x y : Nat) (w : Route) :=
  last (walk ⟨0,0,x.toUInt64⟩ w) == 0 &&
    last (walk ⟨0,0,y.toUInt64⟩ (w.map Fin.rev)) == 0 && exactOn (middlePath w)

def works10 (x y : Nat) (w : Path) :=
  col10 (travel ⟨0,x.toUInt64⟩ w) == 0 &&
    col10 (travel ⟨0,y.toUInt64⟩ (w.map Fin.rev)) == 0 && exactOn (middlePath w)

def proposals (n : Nat) (cost : W → Nat) (works : Nat → Nat → List (Fin n) → Bool)
    (a : ByteArray) (t tries x y : Nat) :=
  if cost x.toUInt64 < t || cost y.toUInt64 < t then [] else
    (List.range tries).filterMap fun i =>
      let w := line n a (pairIndex n x y) (i*51871)
      if works x y w then some (form w) else none

abbrev Atlas (n : Nat) := Vector (Vector (List Cut) n) n

def atlas11 (t tries : Nat) : Atlas 1024 :=
  let a := diagram 10
  Vector.ofFn fun i => Vector.ofFn fun j =>
    proposals 10 cost11 works11 a t tries i.val j.val

def atlas10 (t tries : Nat) : Atlas 512 :=
  let a := diagram 9
  Vector.ofFn fun i => Vector.ofFn fun j =>
    proposals 9 cost10 works10 a t tries i.val j.val

@[inline] def seek {n : Nat} (xs : Atlas n) (x y : Nat) := xs.toArray[x]!.toArray[y]!

@[inline] def dual11 (g : Wide) := mirror11 (inverse11 g)
@[inline] def dual10 (g : Key) := mirror (inverse g)

@[inline] def byPair11 (a : ByteArray) (n : Nat) (h : W) (ls : List Cut) :=
  ls.any fun l => decide (l.cost ≤ n) && test9 a (l.action.act h) (n-l.cost)

@[inline] def byPair10 (a : ByteArray) (n : Nat) (h : W) (ls : List Cut) :=
  ls.any fun l =>
    let x := flip (frame10 (l.action.act h) 0 0 0).x
    decide (l.cost + BinaryBall.distance a (gather x).toNat ≤ n)

def paired11 (a : ByteArray) (xs : Atlas 1024) (n : Nat) (g : Wide) :=
  byPair11 a n (inner11 g) (seek xs (last g) (last (dual11 g)))

def paired10 (a : ByteArray) (xs : Atlas 512) (n : Nat) (g : Key) :=
  byPair10 a n (inner10 g) (seek xs (col10 g) (col10 (dual10 g)))

def double11 (a : ByteArray) (xs : Atlas 1024) (n : Nat) (g : Wide) :=
  paired11 a xs n g || paired11 a xs n (inverse11 g)

def double10 (a : ByteArray) (xs : Atlas 512) (n : Nat) (g : Key) :=
  paired10 a xs n g || paired10 a xs n (inverse g)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
