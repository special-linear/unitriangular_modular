module

public import ExactDiameters.Frames.Reduction.FrameCenterProof
public import ExactDiameters.Frames.Transfer.FrameParity
public import ExactDiameters.Frames.Transfer.SignsEight
public import ExactDiameters.Frames.Transfer.InsideEight
public import ExactDiameters.SevenQuartic
public import ExactDiameters.QuarticReady
public import ExactDiameters.Results.SevenFour

/-! # Combining the six column costs in size eight modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open Frames Frames.Relay Frames.Relay.Cluster

set_option maxHeartbeats 1500000

theorem quartic_append {xs ys : List ℕ}
    (h : check4 3 xs = true) (h' : check4 3 ys = true) : check4 3 (xs ++ ys) = true := by
  simp only [check4,Cluster.range,List.all_append,Bool.and_eq_true] at h h' ⊢
  exact ⟨h,h'⟩

theorem cover_quartic_of_checks (hall : check4 3 ([4,5,6,7,11,12] ++ ([8] ++ ([10] ++ [9]))) = true)
    (hmid : (let d := quartic 3
             let f := conclude (SizeSeven.ops 3) (SizeEight.ops 3) (SizeSeven.products 3)
               (SizeEight.products 3) (SizeEight.adjacent 3) d 30 39 []
             Center.check (SizeSeven.ops 3) (SizeEight.interior 3) (SizeSeven.products 3)
               d.chart d.labels 21 39 2 2 f) = true) : Covers 7 4 39 [] := by
  have h : Correct (SizeSeven.model 3) (SizeEight.model 3) (quartic 3) 22 12 14 357631 :=
    correct _ _ (a := 0) (e := 2) labels_7_4 ready_8_4
  have hm : Ceiling (SizeSeven.model 3) 30 :=
    fun b => diameter_le_iff.mp upper_7_mod_4 (SizeSeven.decode b)
  refine cover_of_bands _ _ (SizeEight.adjacent_fits 3) h.large h.largeGood hm ?_
  intro t hl hu
  by_cases ht : t = 14
  · subst t
    exact Center.center_handled _ _ (SizeEight.interior_laws 3) (SizeSeven.product_laws 3)
      h.valid center_8_4 (by decide) (by decide) extreme_8_4
      (conclude_sound _ _ h (SizeEight.adjacent_fits 3) (SizeSeven.product_laws 3)
        (SizeEight.product_laws 3) hm SizeEight.accurate8 (by decide)) hmid
  refine range_handled _ _ h (SizeEight.adjacent_fits 3) (SizeSeven.all_signs 3)
    (SizeEight.all_signs 3) (SizeEight.compatible 3) (SizeSeven.product_laws 3)
    (SizeEight.product_laws 3) hm SizeEight.accurate7 SizeEight.accurate8 SizeEight.aligned4
    (by decide) (by omega) (by omega) hall ?_ ?_
  · intro i hi hu'
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil]
    omega
  · simp only [List.mem_cons,List.not_mem_nil]
    omega

end UnitriangularModularDiameter.Exact
