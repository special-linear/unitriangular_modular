module

public import ExactDiameters.Frames.Reduction.FrameCentral
public import ExactDiameters.Frames.Transfer.FitEight

/-! # Embedding a central corner and a square of size 6 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 32768

theorem interior_laws (q : ℕ) :
    Relay.Center.Lawful (SizeSeven.model q) (model q) (interior q) where
  core := by intro g; rfl
  back := by
    intro a j g ha hj hc hr
    have parts (b : E q) (i : ℕ) (hi : i < q+1) (h : col b = i) :
        b.a07 = head i ∧ b.a17 = 0 ∧ b.a27 = 0 ∧ b.a37 = 0 ∧ b.a47 = 0 ∧ b.a57 = 0 ∧ b.a67 = 0 := by
      have he : i = col ({zero with a07 := head i} : E q) := by
        simp [col,pushDigit,head,zero,Nat.mod_eq_of_lt hi]
      rw [he] at h
      simpa only [col,push_inj,and_true,zero] using h
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := parts g a ha hc
    obtain ⟨_,u1,u2,u3,u4,u5,u6⟩ := parts (mirror g) j hj hr
    cases g
    simp_all only [interior,mirror]
  cost := by
    intro b hb
    let x := (ops q).mirror ((interior q).frame 0 b)
    have h : (ops q).col x = 0 := by rfl
    have he : (adjacent q).front x = (SizeSeven.ops q).mirror b := by
      obtain ⟨h0,h1,h2,h3,h4,h5⟩ := SizeSeven.zero_col (b := b) hb
      simp only [x,ops,SizeSeven.ops,adjacent,mirror,SizeSeven.mirror,interior,h0,h1,h2,h3,h4,h5]
    rw [← (model q).len_mirror,← (SizeSeven.model q).len_mirror,← he]
    exact Relay.leading_le _ _ (adjacent_fits q) h
  left := by
    intro a b x
    have hz : (head 0 : R q) = 0 := by rfl
    simp only [interior,ops,SizeSeven.ops,mul,SizeSeven.mul,hz,zero_mul,mul_zero,add_zero]
  right := by
    intro a b x
    have hz : (head 0 : R q) = 0 := by rfl
    simp only [interior,ops,SizeSeven.ops,mul,SizeSeven.mul,hz,zero_mul,mul_zero,add_zero,zero_add]
  sign := by
    intro s hs a b
    have he : ∀ i : Fin 64, (2*i.val).testBit 0 = false ∧
        (2*i.val).testBit 1 = i.val.testBit 0 ∧
        (2*i.val).testBit 2 = i.val.testBit 1 ∧
        (2*i.val).testBit 3 = i.val.testBit 2 ∧
        (2*i.val).testBit 4 = i.val.testBit 3 ∧
        (2*i.val).testBit 5 = i.val.testBit 4 ∧
        (2*i.val).testBit 6 = i.val.testBit 5 := by decide
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := he ⟨s,hs⟩
    simp only [interior,ops,SizeSeven.ops,flip,SizeSeven.flip,h0,h1,h2,h3,h4,h5,h6,
      sign,SizeSeven.sign,Bool.false_eq_true,ite_false,one_mul,mul_zero,zero_mul]

end UnitriangularModularDiameter.Exact.Frames.SizeEight
