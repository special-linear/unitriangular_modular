module

public import ExactDiameters.Frames.Transfer.AlternateTransfer
public import ExactDiameters.Joint.JointTransfer
public import ExactDiameters.Frames.Transfer.InsideEight
public import ExactDiameters.Joint.JointCover
public import JointDistributed
public import ExactDiameters.Arithmetic.OpsSevenFive
public import ExactDiameters.Arithmetic.OpsEightFive
public import ExactDiameters.Joint.JointEight
public import ExactDiameters.Frames.Transfer.SignsEight
public import ExactDiameters.QuinaryReady
public import ExactDiameters.Results.SevenFive
public import OddBands

/-! # Sign compatibility and reconstruction of the first row in size 8 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

set_option maxHeartbeats 1300000

theorem SizeSeven.respects (q : ℕ) : Relay.Alternates.Respects (SizeSeven.ops q) := by
  intro s b
  simp only [SizeSeven.ops,SizeSeven.block,SizeSeven.flip,SizeSeven.join,
    SizeSeven.head_push,SizeSeven.drop_push]

namespace SizeEight

theorem reassemble (q : ℕ) : Relay.Joint.Reassemble (ops q) (interior q) := by
  intro v hv
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := zero_col (b := v) hv
  have hh : (head 0 : R q) = 0 := by rfl
  have hd : dropDigit q 0 = 0 := Nat.zero_div _
  cases v
  simp only at *
  simp only [ops,interior,mul,join,row,head_push,drop_push,hh,hd,zero,mul_zero,
    add_zero,zero_add,h0,h1,h2,h3,h4,h5,h6]

end SizeEight

end UnitriangularModularDiameter.Exact.Frames

end

/-! ## Assembling the two reductions in size 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

set_option maxHeartbeats 1500000

theorem data_8_5 :
    Correct (SizeSeven.model 4) (SizeEight.model 4) (quartic 4)
      22 12 14 9718979 :=
  correct _ _ (a := 0) (e := 2) labels_7_5 ready_8_5

theorem ceiling_8_5 : Ceiling (SizeSeven.model 4) 30 :=
  fun b => diameter_le_iff.mp upper_7_mod_5 (SizeSeven.decode b)

theorem cover_8_5_of_checks {t trials : ℕ} {keys : List ℕ}
    (small : ∀ j, 39 ≤ j+30 → j ≤ 14 → j < t →
      Handled (SizeEight.ops 4) (SizeEight.model 4) (quartic 4).outer 39 keys j)
    (run : (let d := quartic 4
            let f := conclude (SizeSeven.quinaryOps) (SizeEight.quinaryOps) (SizeSeven.quinaryProducts) (SizeEight.quinaryProducts)
              (SizeEight.adjacent 4) d 30 39 keys
            Joint.distributed (SizeSeven.quinaryOps) (SizeEight.quinaryOps) (SizeEight.interior 4) (SizeSeven.quinaryProducts)
              (Joint.coordsEight 4) d.chart d.labels 39 f d.outer
              (Joint.prepare 6 5 27) t trials) = true) :
    Covers 7 5 39 keys := by
  rw [SizeSeven.quinary_ops_eq,SizeEight.quinary_ops_eq] at run
  have h := data_8_5
  have hm := ceiling_8_5
  exact Joint.cover _ _ (SizeEight.interior_laws 4) (SizeEight.joint_laws 4)
    (SizeSeven.quinary_laws) h.valid
    (conclude_sound _ _ h (SizeEight.adjacent_fits 4) (SizeSeven.quinary_laws) (SizeEight.quinary_laws)
      hm (by intro he; contradiction) (by decide))
    (SizeEight.adjacent_fits 4) h.large h.largeGood hm small (Joint.distributed_eq _ _ _ _ _ _ _ _ _ run)

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

end

/-! ## Recovering the smaller column lengths in size 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

set_option maxHeartbeats 1500000

variable {keys times xs ys : List ℕ} {l d a b j : ℕ}

theorem rows_8_5_append
    (hx : rows_8_5 keys l d a b times xs = true)
    (hy : rows_8_5 keys l d a b times ys = true) :
    rows_8_5 keys l d a b times (xs ++ ys) = true := by
  simp only [rows_8_5,Joint.range,List.all_append,Bool.and_eq_true] at hx hy ⊢
  exact ⟨hx,hy⟩

theorem smaller_8_5_append
    (hx : smaller_8_5 keys l d times xs = true)
    (hy : smaller_8_5 keys l d times ys = true) :
    smaller_8_5 keys l d times (xs ++ ys) = true := by
  simp only [smaller_8_5,Alternates.range,List.all_append,Bool.and_eq_true] at hx hy ⊢
  exact ⟨hx,hy⟩

theorem rows_8_5_handled (h : rows_8_5 keys l d a b times xs = true)
    (hall : ∀ i, 27 ≤ 22+i → i ≤ 12 → i ∈ xs)
    (hj : j ≤ 12) (hm : j = 12 ∨ j ∈ times) :
    Handled (SizeEight.ops 4) (SizeEight.model 4) (quartic 4).outer 39 keys j := by
  rw [rows_8_5,SizeSeven.quinary_ops_eq,SizeEight.quinary_ops_eq] at h
  exact Joint.range_handled _ _ data_8_5 (SizeEight.adjacent_fits 4) (SizeSeven.all_signs 4)
    (SizeEight.all_signs 4) (SizeEight.compatible 4)
    (SizeSeven.quinary_laws) (SizeEight.quinary_laws) ceiling_8_5
    (SizeEight.interior_laws 4) rfl (SizeEight.joint_laws 4) (SizeEight.reassemble 4)
    (by decide) (SizeSeven.respects 4) (by decide) hj h hall hm

theorem smaller_8_5_handled (h : smaller_8_5 keys l d times xs = true)
    (hall : ∀ i, 28 ≤ 22+i → i ≤ 12 → i ∈ xs)
    (hj : j ≤ 11) (hm : j ∈ times) :
    Handled (SizeEight.ops 4) (SizeEight.model 4) (quartic 4).outer 39 keys j := by
  rw [smaller_8_5,SizeSeven.quinary_ops_eq,SizeEight.quinary_ops_eq] at h
  exact Alternates.range_handled _ _ data_8_5 (SizeEight.adjacent_fits 4) (SizeSeven.all_signs 4)
    (SizeEight.all_signs 4) (SizeEight.compatible 4)
    (SizeSeven.quinary_laws) (SizeEight.quinary_laws) ceiling_8_5
    (by decide) (SizeSeven.respects 4) (by decide) (by omega) h hall hm

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

end
