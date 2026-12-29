module

public import FrameWord

/-! # No overflow in short scalar products -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {q m n : Nat}

theorem residue_eq {w : UInt64} (h : q ≤ 4)
    (hw : w % UInt64.ofNat (q+1) = UInt64.ofNat (n % (q+1))) :
    residue h w = ⟨n % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  apply Fin.ext
  change (w % UInt64.ofNat (q+1)).toNat = n % (q+1)
  rw [hw]
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (Nat.succ_pos q))
    (by unfold UInt64.size; omega))

theorem dot0_spec (h : m ≤ 5) (x y : Fin m) :
    dot0 x y % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val) % m) := by
  simp only [dot0,← UInt64.ofNat_add]
  symm
  apply UInt64.ofNat_mod
  · omega
  · omega

theorem residue0 (h : q ≤ 4) (x y : Fin (q+1)) :
    residue h (dot0 x y) =
      ⟨(x.val + y.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot0_spec (by omega : q+1 ≤ 5) x y)

theorem dot1_spec (h : m ≤ 5) (x y a1 b1 : Fin m) :
    dot1 x y a1 b1 % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val + a1.val*b1.val) % m) := by
  simp only [dot1,← UInt64.ofNat_add,← UInt64.ofNat_mul]
  symm
  apply UInt64.ofNat_mod
  · have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a1.isLt) h) (Nat.le_trans (Nat.le_of_lt b1.isLt) h)
    omega
  · omega

theorem residue1 (h : q ≤ 4) (x y a1 b1 : Fin (q+1)) :
    residue h (dot1 x y a1 b1) =
      ⟨(x.val + y.val + a1.val*b1.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot1_spec (by omega : q+1 ≤ 5) x y a1 b1)

theorem dot2_spec (h : m ≤ 5) (x y a1 b1 a2 b2 : Fin m) :
    dot2 x y a1 b1 a2 b2 % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val + a1.val*b1.val + a2.val*b2.val) % m) := by
  simp only [dot2,← UInt64.ofNat_add,← UInt64.ofNat_mul]
  symm
  apply UInt64.ofNat_mod
  · have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a1.isLt) h) (Nat.le_trans (Nat.le_of_lt b1.isLt) h)
    have h2 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a2.isLt) h) (Nat.le_trans (Nat.le_of_lt b2.isLt) h)
    omega
  · omega

theorem residue2 (h : q ≤ 4) (x y a1 b1 a2 b2 : Fin (q+1)) :
    residue h (dot2 x y a1 b1 a2 b2) =
      ⟨(x.val + y.val + a1.val*b1.val + a2.val*b2.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot2_spec (by omega : q+1 ≤ 5) x y a1 b1 a2 b2)

theorem dot3_spec (h : m ≤ 5) (x y a1 b1 a2 b2 a3 b3 : Fin m) :
    dot3 x y a1 b1 a2 b2 a3 b3 % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val) % m) := by
  simp only [dot3,← UInt64.ofNat_add,← UInt64.ofNat_mul]
  symm
  apply UInt64.ofNat_mod
  · have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a1.isLt) h) (Nat.le_trans (Nat.le_of_lt b1.isLt) h)
    have h2 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a2.isLt) h) (Nat.le_trans (Nat.le_of_lt b2.isLt) h)
    have h3 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a3.isLt) h) (Nat.le_trans (Nat.le_of_lt b3.isLt) h)
    omega
  · omega

theorem residue3 (h : q ≤ 4) (x y a1 b1 a2 b2 a3 b3 : Fin (q+1)) :
    residue h (dot3 x y a1 b1 a2 b2 a3 b3) =
      ⟨(x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot3_spec (by omega : q+1 ≤ 5) x y a1 b1 a2 b2 a3 b3)

theorem dot4_spec (h : m ≤ 5) (x y a1 b1 a2 b2 a3 b3 a4 b4 : Fin m) :
    dot4 x y a1 b1 a2 b2 a3 b3 a4 b4 % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val) % m) := by
  simp only [dot4,← UInt64.ofNat_add,← UInt64.ofNat_mul]
  symm
  apply UInt64.ofNat_mod
  · have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a1.isLt) h) (Nat.le_trans (Nat.le_of_lt b1.isLt) h)
    have h2 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a2.isLt) h) (Nat.le_trans (Nat.le_of_lt b2.isLt) h)
    have h3 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a3.isLt) h) (Nat.le_trans (Nat.le_of_lt b3.isLt) h)
    have h4 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a4.isLt) h) (Nat.le_trans (Nat.le_of_lt b4.isLt) h)
    omega
  · omega

theorem residue4 (h : q ≤ 4) (x y a1 b1 a2 b2 a3 b3 a4 b4 : Fin (q+1)) :
    residue h (dot4 x y a1 b1 a2 b2 a3 b3 a4 b4) =
      ⟨(x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot4_spec (by omega : q+1 ≤ 5) x y a1 b1 a2 b2 a3 b3 a4 b4)

theorem dot5_spec (h : m ≤ 5) (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Fin m) :
    dot5 x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val + a5.val*b5.val) % m) := by
  simp only [dot5,← UInt64.ofNat_add,← UInt64.ofNat_mul]
  symm
  apply UInt64.ofNat_mod
  · have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a1.isLt) h) (Nat.le_trans (Nat.le_of_lt b1.isLt) h)
    have h2 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a2.isLt) h) (Nat.le_trans (Nat.le_of_lt b2.isLt) h)
    have h3 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a3.isLt) h) (Nat.le_trans (Nat.le_of_lt b3.isLt) h)
    have h4 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a4.isLt) h) (Nat.le_trans (Nat.le_of_lt b4.isLt) h)
    have h5 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a5.isLt) h) (Nat.le_trans (Nat.le_of_lt b5.isLt) h)
    omega
  · omega

theorem residue5 (h : q ≤ 4) (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Fin (q+1)) :
    residue h (dot5 x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5) =
      ⟨(x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val + a5.val*b5.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot5_spec (by omega : q+1 ≤ 5) x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5)

theorem dot6_spec (h : m ≤ 5) (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Fin m) :
    dot6 x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val + a5.val*b5.val + a6.val*b6.val) % m) := by
  simp only [dot6,← UInt64.ofNat_add,← UInt64.ofNat_mul]
  symm
  apply UInt64.ofNat_mod
  · have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a1.isLt) h) (Nat.le_trans (Nat.le_of_lt b1.isLt) h)
    have h2 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a2.isLt) h) (Nat.le_trans (Nat.le_of_lt b2.isLt) h)
    have h3 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a3.isLt) h) (Nat.le_trans (Nat.le_of_lt b3.isLt) h)
    have h4 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a4.isLt) h) (Nat.le_trans (Nat.le_of_lt b4.isLt) h)
    have h5 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a5.isLt) h) (Nat.le_trans (Nat.le_of_lt b5.isLt) h)
    have h6 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a6.isLt) h) (Nat.le_trans (Nat.le_of_lt b6.isLt) h)
    omega
  · omega

theorem residue6 (h : q ≤ 4) (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Fin (q+1)) :
    residue h (dot6 x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) =
      ⟨(x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val + a5.val*b5.val + a6.val*b6.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot6_spec (by omega : q+1 ≤ 5) x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6)

theorem dot7_spec (h : m ≤ 5) (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : Fin m) :
    dot7 x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 % UInt64.ofNat m =
      UInt64.ofNat ((x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val + a5.val*b5.val + a6.val*b6.val + a7.val*b7.val) % m) := by
  simp only [dot7,← UInt64.ofNat_add,← UInt64.ofNat_mul]
  symm
  apply UInt64.ofNat_mod
  · have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a1.isLt) h) (Nat.le_trans (Nat.le_of_lt b1.isLt) h)
    have h2 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a2.isLt) h) (Nat.le_trans (Nat.le_of_lt b2.isLt) h)
    have h3 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a3.isLt) h) (Nat.le_trans (Nat.le_of_lt b3.isLt) h)
    have h4 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a4.isLt) h) (Nat.le_trans (Nat.le_of_lt b4.isLt) h)
    have h5 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a5.isLt) h) (Nat.le_trans (Nat.le_of_lt b5.isLt) h)
    have h6 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a6.isLt) h) (Nat.le_trans (Nat.le_of_lt b6.isLt) h)
    have h7 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt a7.isLt) h) (Nat.le_trans (Nat.le_of_lt b7.isLt) h)
    omega
  · omega

theorem residue7 (h : q ≤ 4) (x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : Fin (q+1)) :
    residue h (dot7 x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7) =
      ⟨(x.val + y.val + a1.val*b1.val + a2.val*b2.val + a3.val*b3.val + a4.val*b4.val + a5.val*b5.val + a6.val*b6.val + a7.val*b7.val) % (q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ :=
  residue_eq h (dot7_spec (by omega : q+1 ≤ 5) x y a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7)

end UnitriangularModularDiameter.Exact.Frames
