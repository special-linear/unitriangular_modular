module

public import ExactDiameters.Bands.QuinaryBands
public import ExactDiameters.QuinaryMiddle
public import ExactDiameters.QuinaryRim
public import ExactDiameters.QuinaryTen
public import ExactDiameters.QuinaryNine
public import ExactDiameters.QuinarySeven
public import ExactDiameters.QuinaryEight
public import ExactDiameters.ProductChecks
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
meta import ExactDiameters.OddKeys
public import ExactDiameters.Lower

/-! # Exact diameter in size 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames.Relay.Cluster

set_option maxHeartbeats 1500000

theorem cover_8_mod_5 : Covers 7 5 39 (representativeKeys 8 5) := by
  have he : representativeKeys 8 5 = keys_8_5 := by native_decide
  rw [he]
  refine cover_8_5_of_checks (t := 13) (trials := 8) ?_ joint_8_5
  intro j hj₁ hj₂ hj₃
  refine rows_8_5_handled (rows_8_5_append quinaryRim (rows_8_5_append quinaryTen (rows_8_5_append quinaryNine (rows_8_5_append quinarySeven quinaryEight)))) ?_ (by omega) ?_
  · intro i hi hu
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil]
    omega
  · simp only [List.mem_cons,List.not_mem_nil]
    omega

theorem upper_8_mod_5 : diameter 7 5 ≤ 38 :=
  diameter_le_of_cover cover_8_mod_5 products_8_mod_5

theorem diameter_8_mod_5 : diameter 7 5 = 38 :=
  le_antisymm upper_8_mod_5 lower_8_mod_5

end UnitriangularModularDiameter.Exact
