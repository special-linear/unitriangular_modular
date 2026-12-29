module

public import ExactDiameters.Six.Residues.ResiduePair
meta import SixResidues

/-! # Bit permutations for the synchronized row additions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Chinese

set_option autoImplicit false

theorem full_bit {j : ℕ} (hj : j < size) : full.testBit j = true := by
  rw [full,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

theorem Switch.sound {s : Switch} (h : s.disjoint = true) {z j : ℕ}
    (hz : (s.apply z).testBit j = true) : z.testBit (s.source j) = true := by
  simp only [disjoint,Bool.and_eq_true,beq_iff_eq] at h
  have ha := congrArg (fun x : ℕ => x.testBit j) h.1
  have hb := congrArg (fun x : ℕ => x.testBit j) h.2
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.zero_testBit] at ha hb
  simp only [apply,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] at hz
  cases hs : s.stay.testBit j <;> cases hl : s.low.testBit j <;>
    simp [hs,hl,source,Nat.add_comm s.dist j] at ha hb hz ⊢ <;> grind

private theorem list_sound {ss : List Switch} {z j : ℕ}
    (hs : ss.all Switch.disjoint = true)
    (hz : (ss.foldl (fun w s => s.apply w) z).testBit j = true) :
    z.testBit (source ss j) = true := by
  induction ss generalizing z with
  | nil => exact hz
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at hs
    exact Switch.sound hs.1 (ih hs.2 hz)

private theorem checked_switches :
    (List.finRange 5).all (fun i => (switches i).all Switch.disjoint) = true := by
  native_decide

theorem pull_sound {t : Color} {z : ℕ} {b : B}
    (h : (pull t z).testBit (indexB b) = true) (s : Bool) :
    z.testBit (indexB (move b (t,s))) = true := by
  rw [pull] at h
  split at h
  · rename_i he
    simp only [Bool.or_eq_true,beq_iff_eq] at he
    rcases he with rfl|rfl
    · simp at h
    · exact full_bit (index_lt _)
  · rw [← ((valid_index b).2 t s).2]
    exact list_sound (List.all_eq_true.mp checked_switches t (List.mem_finRange t)) h

end UnitriangularModularDiameter.Exact.FoldedSix.Chinese
