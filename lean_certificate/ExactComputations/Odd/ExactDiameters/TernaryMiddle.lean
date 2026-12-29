module

public import WordFrames
meta import WordFrames
public import JointDistributed
meta import JointDistributed
public import ExactDiameters.OddKeys
meta import ExactDiameters.OddKeys

/-! # Checking sparse boundary vectors in size 9 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

def sparse_9_3 : Bool :=
    (let d := prepare (SizeEight.ops 2) (SizeNine.ops 2) 24 13 15 0 2
     let f := conclude (SizeEight.ternaryOps) (SizeNine.ternaryOps) (SizeEight.ternaryProducts) (SizeNine.ternaryProducts)
       (SizeNine.adjacent 2) d 32 41 keys_9_3
     Joint.distributed (SizeEight.ternaryOps) (SizeNine.ternaryOps) (SizeNine.interior 2) (SizeEight.ternaryProducts)
       (Joint.coordsNine 2) d.chart d.labels 41 f d.outer
       (Joint.prepare 7 3 27) 13 8)

set_option maxHeartbeats 0 in
theorem joint_9_3 : sparse_9_3 = true := by native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
