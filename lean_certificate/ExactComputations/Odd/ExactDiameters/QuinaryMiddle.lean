module

public import WordFrames
meta import WordFrames
public import QuinarySteps
meta import QuinarySteps
public import JointDistributed
meta import JointDistributed
public import ExactDiameters.OddKeys
meta import ExactDiameters.OddKeys

/-! # Checking sparse boundary vectors in size 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

def sparse_8_5 : Bool :=
    (let d := quartic 4
     let f := conclude (SizeSeven.quinaryOps) (SizeEight.quinaryOps) (SizeSeven.quinaryProducts) (SizeEight.quinaryProducts)
       (SizeEight.adjacent 4) d 30 39 keys_8_5
     Joint.distributed (SizeSeven.quinaryOps) (SizeEight.quinaryOps) (SizeEight.interior 4) (SizeSeven.quinaryProducts)
       (Joint.coordsEight 4) d.chart d.labels 39 f d.outer
       (Joint.prepare 6 5 27) 13 8)

/-- Share the smaller distance table between the column and corner checks. -/
def sparseWith (d : Data 5 4 (SizeSeven.E 4) (SizeEight.E 4)) : Bool :=
  let f := conclude SizeSeven.quinaryOps SizeEight.quinaryOps SizeSeven.quinaryProducts
    SizeEight.quinaryProducts (SizeEight.adjacent 4) d 30 39 keys_8_5
  Joint.Quinary.run d.chart d.labels f d.outer (Joint.prepare 6 5 27) 13 8

theorem sparse_eq : sparse_8_5 = sparseWith (quartic 4) := by
  simp only [sparse_8_5, sparseWith, Joint.Quinary.run_eq]

set_option maxHeartbeats 0 in
theorem joint_8_5 : sparse_8_5 = true := by
  rw [sparse_eq]
  native_decide

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
