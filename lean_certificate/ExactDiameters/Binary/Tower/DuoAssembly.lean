module

public import ExactDiameters.Binary.Boundary.StreamCover

/-! # The binary coverage criterion in size eleven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Exhaust lower total costs in increasing order. The last test uses
the resulting lower bound for all four pairs of boundary vectors. -/
theorem full_cover {a : ByteArray} {keys : List ℕ} (ha : labels a = true)
    (h12 : Stream.advance a keys (suite 10 12 5 6 3 1) 12 13 1 1 3 [10,11,12] = true)
    (h13 : Stream.advance a keys (suite 9 13 5 6 3 1) 13 13 2 2 3 [9,10,11,12] = true)
    (h14 : Stream.advance a keys (suite 8 14 5 6 3 1) 14 12 2 2 3 [8,9,10,11] = true)
    (h15 : Stream.outer a keys (suite 7 15 0 6 0 1) 15 3 = true) :
    Covers 10 2 65 keys := by
  have g12 : Guard11 keys 12 := initial11
  have g13 : Guard11 keys 13 :=
    Stream.advance_sound ha g12 (by decide) (by
      intro i hi hu
      simp only [List.mem_cons,List.not_mem_nil]
      omega) h12
  have g14 : Guard11 keys 14 :=
    Stream.advance_sound ha g13 (by decide) (by
      intro i hi hu
      simp only [List.mem_cons,List.not_mem_nil]
      omega) h13
  have g15 : Guard11 keys 15 :=
    Stream.advance_sound ha g14 (by decide) (by
      intro i hi hu
      simp only [List.mem_cons,List.not_mem_nil]
      omega) h14
  exact Stream.outer_sound ha h15 g15

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
