module

public import CompositeStack

/-! # Reusing the first row in the sparse cost bands

An inverse residual factors into the inverse of its first row and
the inverse of its middle block. Form the first product for each
possible row just once. The middle block then determines its parity
and the score of its first row. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

open FoldedSix.Chinese

structure FirstRow where
  left : E 5
  reflected : E 5
  color : Nat

def factor (p : Lift 5 (E 5)) (r : Nat) : FirstRow :=
  let u := mul p.build (inv (join 5 0 r))
  ⟨u,mirror u,shade u⟩

structure Indexed where
  p : Lift 5 (E 5)
  back : E 5
  rows : Vector (List FirstRow) (width 5 5)

def indexed (x : Sparse 5) : Indexed :=
  let data := Vector.ofFn (n := width 5 5) fun r => factor x.p r.val
  ⟨x.p,x.back,Vector.ofFn fun i => (atV x.rows i.val).map fun r =>
    if h : r < width 5 5 then data[r] else factor x.p r⟩

variable {c : Classes}

@[inline] def verifyRow (z : Aux) (a : Stock c) (u v : E 5) (k score : Nat) (r : FirstRow) :=
  (r.color+k)%2 != 1 || decide ((get z.ps (endCol v r.reflected)).score < score) ||
    accept6 z a (mul r.left u)

def blockTest (z : Aux) (a : Stock c) (l : List Indexed) (h : Nat) :=
  let b := join 5 h 0
  let u := inv b
  let v := mirror u
  let k := shade u
  l.all fun x =>
    let w := endCol b x.back / 6
    (atV x.rows w).all (verifyRow z a u v k x.p.score)

def directFast (z : Aux) (a : Stock c) (t depth : Nat) :=
  let l := (sparse z.ps t).map indexed
  Slices.all (blockTest z a l) 0 (blocks 5 5) depth

def bandFast (z : Aux) (a : Stock c) (depth t : Nat) :=
  if t < 14 then lowerBand z a depth t
  else directFast z a t depth

@[noinline] def verifyFast (z : Aux) (a : Stock c) (depth : Nat) (ts : List Nat) :=
  a.done && trained z && ts.all (bandFast z a depth)

def checkFast (n depth : Nat) (ts : List Nat) :=
  let c := classes n
  complete c && verifyFast (auxiliary 15) (stock c) depth ts

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
