module

public import StackSeven
public import SixTails

/-! # The seven-row tests modulo six

Lift the large residuals at costs nine through thirteen. At the two
highest costs the inverse row test is sparse enough to enumerate the
remaining middle blocks directly. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

open FoldedSix.Chinese

variable {q : Nat}

structure Sparse (q : Nat) where
  p : Lift 5 (E q)
  back : E q
  rows : Vector (List Nat) (width 5 q)

def sparse (ps : Table q) (t : Nat) : List (Sparse q) :=
  (candidates (ops q) ps t).map fun v =>
    let p := get ps v
    ⟨p,inv p.build,groups (ops q) ps p⟩

def rowCase (ps : Table q) (accept : E q → Bool) (p : Lift 5 (E q)) (h r : Nat) :=
  let g := mul p.build (inv (join q h r))
  decide ((get ps (col (mirror g))).score < p.score) || accept g

def testBlock (ps : Table q) (accept : E q → Bool) (l : List (Sparse q)) (h : Nat) :=
  let b := join q h 0
  l.all fun x =>
    let v := endCol b x.back / (q+1)
    (atV x.rows v).all (rowCase ps accept x.p h)

def direct (ps : Table q) (accept : E q → Bool) (t depth : Nat) :=
  let l := sparse ps t
  Slices.all (testBlock ps accept l) 0 (blocks 5 q) depth

structure Aux where
  c : FoldedSix.Chart
  a : ByteArray
  rp : FoldedSix.Plans 5
  cuts : FoldedSix.Deep.Cuts 5
  ps : Table 5
  xs : Extra 5

def auxiliary (radius : Nat) : Aux :=
  let c := FoldedSix.chart 5
  let rp := FoldedSix.plans 5 15
  ⟨c,FoldedSix.generate 5 c 20,rp,FoldedSix.Deep.cuts rp 15 16,plans (ops 5) radius,options (ops 5) radius⟩

def trained (z : Aux) :=
  FoldedSix.valid 5 z.c z.a 20 &&
    FoldedSix.every (FoldedSix.Direct.clears z.rp) (FoldedSix.count 5) &&
    all (good (ops 5) z.ps 15) (count 5 5)

variable {c : Classes}

def thorough (z : Aux) (a : Stock c) : Solver 5 :=
  fun d b => within a d b || FoldedSix.Direct.close z.rp z.c z.a d b ||
    FoldedSix.Deep.sweep z.cuts z.c z.a d b

def accept6 (z : Aux) (a : Stock c) (g : E 5) :=
  shade g != 1 || finish z.ps z.xs (within a) (thorough z a) 26 35 [] g

def lowerBand (z : Aux) (a : Stock c) (depth t : Nat) :=
  let ds := directory z.ps t
  checkBoth a (33-t) depth (residual z.ps ds (accept6 z a))

def costBand (z : Aux) (a : Stock c) (depth t : Nat) :=
  if t < 14 then lowerBand z a depth t
  else direct z.ps (accept6 z a) t depth

@[noinline] def verify6 (c : Classes) (z : Aux) (a : Stock c) (depth : Nat) (ts : List Nat) :=
  a.done && trained z && ts.all (costBand z a depth)

def check6 (n depth : Nat) (ts : List Nat) :=
  let c := classes n
  complete c && verify6 c (auxiliary 15) (stock c) depth ts

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
