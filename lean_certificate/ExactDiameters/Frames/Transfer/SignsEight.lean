module

public import ExactDiameters.Frames.Transfer.FitEight
public import ExactDiameters.Frames.Reduction.FrameGrid

/-! # Diagonal signs on a leading square of size 7 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 32768

theorem compatible (q : ℕ) :
    Relay.Cluster.Compatible (SizeSeven.ops q) (ops q) (adjacent q) := by
  intro i hi b
  have he : i.testBit 6 = false := by
    have hh : ∀ t : Fin 64, t.val.testBit 6 = false := by decide
    exact hh ⟨i,hi⟩
  simp [adjacent,ops,SizeSeven.ops,flip,SizeSeven.flip,he,sign,SizeSeven.sign]

end UnitriangularModularDiameter.Exact.Frames.SizeEight
