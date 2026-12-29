module

public import FrameCluster

/-! # Choosing a residual under signs fixing its last column -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q : Nat} {E : Type} (o : Ops k q E)

inductive Row where
  | lower
  | compare (ties : List Nat)
  deriving Inhabited

def stabilizer (v : Nat) :=
  (List.range (signs k)).filter fun s => o.col (o.flip s (o.column v)) == v

def classify (l : List Nat) (r : Nat) :=
  let b := o.join 0 r
  let f := fun s => o.row (o.flip s b)
  if l.any (fun s => decide (f s < r)) then Row.lower else
    Row.compare (l.filter fun s => (s != 0) && (f s == r))

abbrev Ranking (k q : Nat) := Vector (Vector Row (width k q)) (count k q)

def ranking : Ranking k q :=
  let trivial := Vector.replicate (width k q) (Row.compare [])
  Vector.ofFn fun i =>
    if o.normal i.val == i.val then
      let l := stabilizer o i.val
      Vector.ofFn fun j => classify o l j.val
    else trivial

def skip (rank : Ranking k q) (g : E) :=
  match atV (atV rank (o.col g)) (o.row g) with
  | .lower => true
  | .compare l =>
    let h := o.block g
    l.any (fun s => decide (o.block (o.flip s g) < h))

/-- A test of minimum cost can choose the least row and then the least
inner block among the remaining diagonal conjugates. -/
def reduced (rank : Ranking k q) (pass : E → Bool) (g : E) :=
  skip o rank g || pass g

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
