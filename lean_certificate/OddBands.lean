module

public import JointRange
public import WordFrames

/-! # Checking the two lowest ranges of column lengths -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

def rows_9_3 (keys : List Nat) (limit levels depth paths : Nat)
    (times inner : List Nat) :=
  Joint.range (SizeEight.ternaryOps) (SizeNine.ternaryOps) (SizeNine.interior 2)
    (SizeEight.ternaryProducts) (SizeNine.ternaryProducts) (SizeNine.adjacent 2) (prepare (SizeEight.ternaryOps) (SizeNine.ternaryOps) 24 13 15 0 2)
    32 41 12 limit levels depth keys times inner (Joint.prepare 7 3 27) paths

def smaller_9_3 (keys : List Nat) (limit levels : Nat) (times inner : List Nat) :=
  Alternates.range (SizeEight.ternaryOps) (SizeEight.ternaryProducts) (SizeNine.ternaryOps)
    (SizeNine.ternaryProducts) (SizeNine.adjacent 2) (prepare (SizeEight.ternaryOps) (SizeNine.ternaryOps) 24 13 15 0 2)
    32 41 30 limit levels keys times inner

def rows_8_5 (keys : List Nat) (limit levels depth paths : Nat)
    (times inner : List Nat) :=
  Joint.range (SizeSeven.quinaryOps) (SizeEight.quinaryOps) (SizeEight.interior 4)
    (SizeSeven.quinaryProducts) (SizeEight.quinaryProducts) (SizeEight.adjacent 4) (quartic 4)
    30 39 12 limit levels depth keys times inner (Joint.prepare 6 5 27) paths

def smaller_8_5 (keys : List Nat) (limit levels : Nat) (times inner : List Nat) :=
  Alternates.range (SizeSeven.quinaryOps) (SizeSeven.quinaryProducts) (SizeEight.quinaryOps)
    (SizeEight.quinaryProducts) (SizeEight.adjacent 4) (quartic 4)
    30 39 28 limit levels keys times inner

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
