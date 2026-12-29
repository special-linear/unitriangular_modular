module

public import StackSeven

/-! # Second lifts over the field of seven elements -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

variable {q : Nat}

def quick (rp : FoldedSix.Plans q) (c : FoldedSix.Chart) (a : ByteArray) : Solver q :=
  FoldedSix.Direct.quick rp c a

def strong (rp : FoldedSix.Plans q) (c : FoldedSix.Chart) (a : ByteArray)
    (xs : FoldedSix.Deep.Cuts q) : Solver q :=
  fun d b => FoldedSix.Direct.close rp c a d b || FoldedSix.Deep.sweep xs c a d b

def keys7 : List Nat := [14248633804461,14284210862061,99699656428953]

def middle (b : FoldedSix.E q) : E q :=
  ⟨0,0,b.a01,0,b.a02,b.a12,0,b.a03,b.a13,b.a23,0,b.a04,b.a14,b.a24,b.a34,head 3,0,0,0,0,0⟩

structure Tables (q : Nat) where
  c : FoldedSix.Chart
  a : ByteArray
  rp : FoldedSix.Plans q
  alternatives : FoldedSix.Deep.Cuts q
  ps : Table q
  xs : Extra q

def tables (q : Nat) : Tables q :=
  let c := FoldedSix.chart q
  let rp := FoldedSix.plans q 11
  ⟨c,FoldedSix.generate q c 19,rp,FoldedSix.Deep.cuts rp 11 16,plans (ops q) 13,options (ops q) 13⟩

def ready (z : Tables q) : Bool :=
  FoldedSix.valid q z.c z.a 19 &&
  FoldedSix.every (FoldedSix.good z.rp 11) (FoldedSix.count q) &&
  FoldedSix.every (FoldedSix.Direct.clears z.rp) (FoldedSix.count q) &&
  FoldedSix.Sieve.permutes q 115222 &&
  all (good (ops q) z.ps 13) (count 5 q)

def recognize (z : Tables q) :=
  finish z.ps z.xs (quick z.rp z.c z.a) (strong z.rp z.c z.a z.alternatives) 25 35 keys7

def advance (z : Tables q) (t : Nat) (ds : Directory q) (g : FoldedSix.E q) :=
  FoldedSix.Deep.sweep z.alternatives z.c z.a (35-t-1) g ||
    FoldedSix.Relay.restore (residual z.ps ds (recognize z)) g

def liftBand (z : Tables q) (t depth : Nat) (ts : List Nat) :=
  let ds := directory z.ps t
  FoldedSix.Relay.passed z.rp z.c z.a (35-t) 11 depth (advance z t ds) ts

def lastColumns (ps : Table q) :=
  all (fun v =>
    ((normal q v != v) || ((get ps v).word.length != 13) || v == 3) &&
    (decide ((get ps v).score < (get ps 3).score) || v == 3 || v == 4)) (count 5 q)

def lastBand (z : Tables q) (depth : Nat) :=
  lastColumns z.ps &&
    FoldedSix.parallel (fun i =>
      FoldedSix.every (fun j => recognize z (middle (FoldedSix.join q z.c.reps[i]! z.c.rows[j]!)))
        z.c.rows.size) 0 z.c.reps.size depth

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
