module

public import ExactDiameters.Frames.Transfer.AlternateTransfer
public import ExactDiameters.Joint.JointTransfer
public import ExactDiameters.Frames.Transfer.InsideNine
public import ExactDiameters.Joint.JointCover
public import JointDistributed
public import ExactDiameters.Joint.JointNine
public import ExactDiameters.Arithmetic.OpsEightThree
public import ExactDiameters.Arithmetic.OpsNineThree
public import ExactDiameters.Frames.Transfer.SignsNine
public import ExactDiameters.TernaryReady
public import ExactDiameters.Results.EightThree
public import OddBands
public import ExactDiameters.Common.SliceBounds

/-! # Sign compatibility and reconstruction of the first row in size 9 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

set_option maxHeartbeats 1300000

theorem SizeEight.respects (q : ℕ) : Relay.Alternates.Respects (SizeEight.ops q) := by
  intro s b
  simp only [SizeEight.ops,SizeEight.block,SizeEight.flip,SizeEight.join,
    SizeEight.head_push,SizeEight.drop_push]

namespace SizeNine

theorem reassemble (q : ℕ) : Relay.Joint.Reassemble (ops q) (interior q) := by
  intro v hv
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col (b := v) hv
  have hh : (head 0 : R q) = 0 := by rfl
  have hd : dropDigit q 0 = 0 := Nat.zero_div _
  cases v
  simp only at *
  simp only [ops,interior,mul,join,row,head_push,drop_push,hh,hd,zero,mul_zero,
    add_zero,zero_add,h0,h1,h2,h3,h4,h5,h6,h7]

end SizeNine

end UnitriangularModularDiameter.Exact.Frames

end

/-! ## Assembling the two reductions in size 9 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

set_option maxHeartbeats 1500000

theorem data_9_3 :
    Correct (SizeEight.model 2) (SizeNine.model 2) (prepare (SizeEight.ops 2) (SizeNine.ops 2) 24 13 15 0 2)
      24 13 15 4498126 :=
  correct _ _ (a := 0) (e := 2) labels_8_3 ready_9_3

theorem ceiling_9_3 : Ceiling (SizeEight.model 2) 32 :=
  fun b => diameter_le_iff.mp upper_8_mod_3 (SizeEight.decode b)

theorem cover_9_3_of_checks {t trials : ℕ} {keys : List ℕ}
    (small : ∀ j, 41 ≤ j+32 → j ≤ 15 → j < t →
      Handled (SizeNine.ops 2) (SizeNine.model 2) (prepare (SizeEight.ops 2) (SizeNine.ops 2) 24 13 15 0 2).outer 41 keys j)
    (run : (let d := prepare (SizeEight.ops 2) (SizeNine.ops 2) 24 13 15 0 2
            let f := conclude (SizeEight.ternaryOps) (SizeNine.ternaryOps) (SizeEight.ternaryProducts) (SizeNine.ternaryProducts)
              (SizeNine.adjacent 2) d 32 41 keys
            Joint.distributed (SizeEight.ternaryOps) (SizeNine.ternaryOps) (SizeNine.interior 2) (SizeEight.ternaryProducts)
              (Joint.coordsNine 2) d.chart d.labels 41 f d.outer
              (Joint.prepare 7 3 27) t trials) = true) :
    Covers 8 3 41 keys := by
  rw [SizeEight.ternary_ops_eq,SizeNine.ternary_ops_eq] at run
  have h := data_9_3
  have hm := ceiling_9_3
  exact Joint.cover _ _ (SizeNine.interior_laws 2) (SizeNine.joint_laws 2)
    (SizeEight.ternary_laws) h.valid
    (conclude_sound _ _ h (SizeNine.adjacent_fits 2) (SizeEight.ternary_laws) (SizeNine.ternary_laws)
      hm (by intro he; contradiction) (by decide))
    (SizeNine.adjacent_fits 2) h.large h.largeGood hm small (Joint.distributed_eq _ _ _ _ _ _ _ _ _ run)

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

end

/-! ## Recovering the smaller column lengths in size 9 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

set_option maxHeartbeats 1500000

variable {keys times xs ys : List ℕ} {l d a b j : ℕ}

/-- A longer inner range may use more subdivisions of the same interval.
Only pointwise success matters when joining it to the other ranges. -/
theorem rows_9_3_depth {d' : ℕ} (h : rows_9_3 keys l d a b times xs = true) :
    rows_9_3 keys l d' a b times xs = true := by
  simp only [rows_9_3, Joint.range, List.all_eq_true] at h ⊢
  intro i hi
  have hx := h i hi
  simp only [Stages.sweep, Alternates.sweep] at hx ⊢
  exact Slices.of_points (Slices.spec hx)

theorem rows_9_3_append
    (hx : rows_9_3 keys l d a b times xs = true)
    (hy : rows_9_3 keys l d a b times ys = true) :
    rows_9_3 keys l d a b times (xs ++ ys) = true := by
  simp only [rows_9_3,Joint.range,List.all_append,Bool.and_eq_true] at hx hy ⊢
  exact ⟨hx,hy⟩

theorem smaller_9_3_append
    (hx : smaller_9_3 keys l d times xs = true)
    (hy : smaller_9_3 keys l d times ys = true) :
    smaller_9_3 keys l d times (xs ++ ys) = true := by
  simp only [smaller_9_3,Alternates.range,List.all_append,Bool.and_eq_true] at hx hy ⊢
  exact ⟨hx,hy⟩

theorem rows_9_3_handled (h : rows_9_3 keys l d a b times xs = true)
    (hall : ∀ i, 29 ≤ 24+i → i ≤ 13 → i ∈ xs)
    (hj : j ≤ 12) (hm : j = 12 ∨ j ∈ times) :
    Handled (SizeNine.ops 2) (SizeNine.model 2) (prepare (SizeEight.ops 2) (SizeNine.ops 2) 24 13 15 0 2).outer 41 keys j := by
  rw [rows_9_3,SizeEight.ternary_ops_eq,SizeNine.ternary_ops_eq] at h
  exact Joint.range_handled _ _ data_9_3 (SizeNine.adjacent_fits 2) (SizeEight.all_signs 2)
    (SizeNine.all_signs 2) (SizeNine.compatible 2)
    (SizeEight.ternary_laws) (SizeNine.ternary_laws) ceiling_9_3
    (SizeNine.interior_laws 2) rfl (SizeNine.joint_laws 2) (SizeNine.reassemble 2)
    (by decide) (SizeEight.respects 2) (by decide) hj h hall hm

theorem smaller_9_3_handled (h : smaller_9_3 keys l d times xs = true)
    (hall : ∀ i, 30 ≤ 24+i → i ≤ 13 → i ∈ xs)
    (hj : j ≤ 11) (hm : j ∈ times) :
    Handled (SizeNine.ops 2) (SizeNine.model 2) (prepare (SizeEight.ops 2) (SizeNine.ops 2) 24 13 15 0 2).outer 41 keys j := by
  rw [smaller_9_3,SizeEight.ternary_ops_eq,SizeNine.ternary_ops_eq] at h
  exact Alternates.range_handled _ _ data_9_3 (SizeNine.adjacent_fits 2) (SizeEight.all_signs 2)
    (SizeNine.all_signs 2) (SizeNine.compatible 2)
    (SizeEight.ternary_laws) (SizeNine.ternary_laws) ceiling_9_3
    (by decide) (SizeEight.respects 2) (by decide) (by omega) h hall hm

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

end
