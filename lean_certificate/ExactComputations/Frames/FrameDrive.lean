module

public import FrameRank

/-! # Successive budgets in the last two columns -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q : Nat} {E F : Type} (o : Ops k q E) (z : Ops (k+1) q F)
    (v : Arithmetic E) (u : Arithmetic F) (r : Link E F)

structure Data (k q : Nat) (E F : Type) where
  chart : Chart
  labels : ByteArray
  small : Plans k q E
  inner : Paths k q E
  short : Paths k q E
  outer : Plans (k+1) q F
  paths : Paths (k+1) q F
  pair : Paths (k+1) q F

def prepare [BEq E] [BEq F] (base first radius a b : Nat) : Data k q E F :=
  let c := chart o
  let small := plans o first
  let outer := plans z radius
  let w := choices o small first a
  let ws := choices z outer radius b
  ⟨c,generate o c base,small,w,trim w 3,outer,ws,trim ws 2⟩

def ready (first radius undo : Nat) :=
  let small := plans o first
  let outer := plans z radius
  all (good o small first) (count k q) && permutes k q undo &&
    all (good z outer radius) (count (k+1) q) && stable z outer &&
    all (fun i => (q+1) % 2 == 1 ||
      z.shade (get outer i).build == (get outer i).word.length % 2) (count (k+1) q)

variable (d : Data k q E F)

def quickBound : Solver E := fun budget g =>
  quick o d.short (value v d.chart d.labels) budget g

def strongBound : Solver E := fun budget g =>
  close o d.inner (value v d.chart d.labels) budget g 1

/-- Try inexpensive reductions in all orientations before a deeper search. -/
def conclude [BEq F] (cap target : Nat) (keys : List Nat) (g : F) :=
  let n := target-1
  let f := quickBound o v d
  let h := strongBound o v d
  ((q+1)%2 == 0 && z.shade g != target%2) ||
    checkEnds z u r d.pair f cap n g ||
    checkEnds z u r d.paths f cap n g ||
    hunt z u r d.pair f cap n g 1 ||
    checkEnds z u r d.paths h cap n g ||
    hunt z u r d.paths f cap n g 1 ||
    hunt z u r d.pair f cap n g 2 ||
    exceptional z keys g ||
    hunt z u r d.paths f cap n g 2 ||
    hunt z u r d.paths h cap n g 1 ||
    hunt z u r d.pair f cap n g 3 ||
    hunt z u r d.paths f cap n g 3 ||
    hunt z u r d.paths h cap n g 2 ||
    hunt z u r d.paths h cap n g 3

def tests [BEq F] (cap target : Nat) (keys times : List Nat) :=
  let accept := conclude o z v u r d cap target keys
  times.map fun t =>
    let ds := index o z u d.outer t
    (target-t, test o (testRow o z u r d.outer accept ds))

def pass (ts : List (Nat × (E → Bool))) (b : E) :=
  ts.all fun p =>
    ((q+1)%2 == 0 && o.shade b != p.1%2) ||
    (decide (0 < p.1) &&
      (quickBound o v d (p.1-1) b || strongBound o v d (p.1-1) b)) ||
    p.2 b

def range [BEq F] (cap target threshold depth : Nat) (keys times inner : List Nat) :=
  let f := pass o v d (tests o z v u r d cap target keys times)
  let vis := visit o d.small v (reduced o (ranking o) f)
  inner.all (sweep o d.small d.chart d.labels v.col vis depth threshold)

def quartic (q : Nat) := prepare (SizeSeven.ops q) (SizeEight.ops q) 22 12 14 0 2

def check4 (depth : Nat) (inner : List Nat) :=
  range (SizeSeven.ops 3) (SizeEight.ops 3) (SizeSeven.products 3) (SizeEight.products 3)
    (SizeEight.adjacent 3) (quartic 3) 30 39 26 depth [] [13,12,11,10,9] inner

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
