module

public import FrameStage
public import JointGrid

/-! # Applying pairs of boundary tests to the largest column cost of a band -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

open Cluster

variable {k q : Nat} {E F : Type} (o : Ops k q E) (z : Ops (k+1) q F)
    (w : Center.Interior E F) (v : Arithmetic E) (u : Arithmetic F) (r : Link E F)
    (d : Cluster.Data k q E F)

/-- A word below the smallest budget settles all the tests at once.
The remaining, larger budgets can still use a one-letter change. -/
def tryLifts (depth floor : Nat) (tests : List (Nat × (E → Bool))) (b : E) :=
  (decide (0 < floor) && (quickBound o v d (floor-1) b ||
    close o d.inner (value v d.chart d.labels) (floor-1) b depth)) ||
  tests.all fun p =>
    (decide (floor < p.1) &&
      (quickBound o v d (p.1-1) b ||
        close o d.inner (value v d.chart d.labels) (p.1-1) b 1)) || p.2 b

def range [BEq E] [BEq F] (cap target t limit layers depth : Nat)
    (keys times inner : List Nat) (h : Search) (n : Nat) :=
  let front := extended o z w v u r target d cap keys t h n
  let tests := front :: Cluster.tests o z v u r d cap target keys times
  let f := tryLifts o v d depth (target-t) tests
  let pairs := Joint.prepare k (q+1) 24
  let down := Vector.ofFn (n := blocks k q) fun h => Alternates.lower o h.val
  inner.all (Stages.sweep o v d.small d.chart d.labels (target-t) f d.inner down
    limit layers pairs (min 4 n))

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
