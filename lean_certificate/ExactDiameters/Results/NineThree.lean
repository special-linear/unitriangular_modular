module

public import ExactDiameters.Bands.TernaryBands
public import ExactDiameters.TernaryMiddle
public import ExactDiameters.TernaryRim
public import ExactDiameters.TernaryTen
public import ExactDiameters.TernaryNine
public import ExactDiameters.TernaryEight
public import ExactDiameters.ProductChecks
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
meta import ExactDiameters.OddKeys
public import ExactDiameters.Lower

/-! # Exact diameter in size 9 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames.Relay.Cluster

set_option maxHeartbeats 1500000

theorem cover_9_mod_3 : Covers 8 3 41 (representativeKeys 9 3) := by
  have he : representativeKeys 9 3 = keys_9_3 := by native_decide
  rw [he]
  refine cover_9_3_of_checks (t := 13) (trials := 8) ?_ joint_9_3
  intro j hj₁ hj₂ hj₃
  refine rows_9_3_handled (rows_9_3_append ternaryRim (rows_9_3_append ternaryTen (rows_9_3_append ternaryNine (rows_9_3_depth ternaryEight)))) ?_ (by omega) ?_
  · intro i hi hu
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil]
    omega
  · simp only [List.mem_cons,List.not_mem_nil]
    omega

theorem upper_9_mod_3 : diameter 8 3 ≤ 40 :=
  diameter_le_of_cover cover_9_mod_3 products_9_mod_3

theorem diameter_9_mod_3 : diameter 8 3 = 40 :=
  le_antisymm upper_9_mod_3 lower_9_mod_3

end UnitriangularModularDiameter.Exact
