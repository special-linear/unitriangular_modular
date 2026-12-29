module

public import ExactDiameters.Six.Chart.SignedChart
public import ExactDiameters.Seven.StackSolve
public import SevenStack

/-! # The extremal column of cost thirteen

The corner is fixed by normalization. When the last column and first row
both have maximal score, their remaining entries vanish. The diagonal
signs on the five middle coordinates are still free. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 1300000

variable {q : ℕ} {ps : Table 6} {y : E 6} {z : Tables 6} {depth : ℕ}

theorem middle_flip {s : ℕ} (hs : s < 16) (b : FoldedSix.E q) :
    flip (2*s) (middle b) = middle (FoldedSix.flip s b) := by
  have he : ∀ i : Fin 16, (2*i.val).testBit 0 = false ∧
      (2*i.val).testBit 1 = i.val.testBit 0 ∧
      (2*i.val).testBit 2 = i.val.testBit 1 ∧
      (2*i.val).testBit 3 = i.val.testBit 2 ∧
      (2*i.val).testBit 4 = i.val.testBit 3 ∧
      (2*i.val).testBit 5 = i.val.testBit 4 := by decide
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := he ⟨s,hs⟩
  simp only [flip,middle,FoldedSix.flip,h0,h1,h2,h3,h4,h5,sign,FoldedSix.sign,
    Bool.false_eq_true,ite_false,one_mul,mul_zero,zero_mul]

def interior (y : E q) : FoldedSix.E q :=
  ⟨y.a12,y.a13,y.a23,y.a14,y.a24,y.a34,y.a15,y.a25,y.a35,y.a45,0,0,0,0,0⟩

theorem middle_of_ends (hc : col y = 3) (hr : col (mirror y) = 3 ∨ col (mirror y) = 4) :
    middle (interior y) = y := by
  change col y = col (column 6 3) at hc
  change col (mirror y) = col (column 6 3) ∨ col (mirror y) = col (column 6 4) at hr
  have he : col (mirror y) = col (column 6 3) := by
    rcases hr with h|h
    · exact h
    · have h0 := (push_inj.mp hc).1
      have h1 := (push_inj.mp h).1
      exact False.elim ((by decide : (column 6 3).a06 ≠ (column 6 4).a06) (h0.symm.trans h1))
  have ee : ∀ b : E 6, col b = col (column 6 3) →
      b.a06 = head 3 ∧ b.a16 = 0 ∧ b.a26 = 0 ∧ b.a36 = 0 ∧ b.a46 = 0 ∧ b.a56 = 0 := by
    intro b hb
    simp only [col,push_inj,and_true] at hb
    exact hb
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ee y hc
  obtain ⟨_,u1,u2,u3,u4,u5⟩ := ee (mirror y) he
  cases y
  simp_all only [middle,interior,mirror]

theorem middle_of_cost (hv : lastColumns ps = true) (hn : normal 6 (col y) = col y)
    (ht : (get ps (col y)).word.length = 13) (hy : Minimal (ops 6) ps y) :
    middle (interior y) = y := by
  have hc := (Bool.and_eq_true _ _ |>.mp (all_spec hv _ (col_lt y))).1
  have hr := (Bool.and_eq_true _ _ |>.mp (all_spec hv _ (col_lt (mirror y)))).2
  have he : col y = 3 := by simpa only [hn,ht,bne_self_eq_false,Bool.false_or,beq_iff_eq] using hc
  have hh : (get ps (col y)).score ≤ (get ps (col (mirror y))).score := hy.2.1
  rw [he] at hh
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_lt.mpr hh,false_or] at hr
  exact middle_of_ends he hr

theorem lastBand_sound (hc : FoldedSix.chartOK 6 z.c = true)
    (hf : Recognizes 35 keys7 (recognize z)) (h : lastBand z depth = true)
    (hn : normal 6 (col y) = col y) (ht : (get z.ps (col y)).word.length = 13)
    (hy : Minimal (ops 6) z.ps y) (hl : 35 ≤ cost y) : (model 6).Named keys7 y := by
  rw [lastBand,Bool.and_eq_true] at h
  have he := middle_of_cost h.1 hn ht hy
  obtain ⟨hi,hj,s,hs,hb⟩ := FoldedSix.signed_representative hc (interior y) rfl
  have ht := FoldedSix.every_spec (FoldedSix.parallel_spec h.2 _ (Nat.zero_le _) (by simpa using hi)) _ hj
  have hs' : 2*s < signs 5 := by change 2*s < 64; omega
  apply (model 6).named_flip hs'
  apply hf
  · rw [cost, (model 6).len_flip _ hs']
    exact hl
  change recognize z (flip (2*s) y) = true
  conv => arg 1; arg 2; arg 2; rw [← he]
  rw [middle_flip hs,hb]
  exact ht

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
