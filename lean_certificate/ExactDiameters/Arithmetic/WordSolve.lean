module

public import WordFrames
public import ExactDiameters.Arithmetic.WordDigits
public import ExactDiameters.Frames.Models.FrameModel
import Mathlib.Tactic.Ring

/-! # Triangular substitution over a finite residue ring -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

open Fin.CommRing

variable {q : ℕ}

theorem opposite_eq (x : Fin (q+1)) : opposite x = -x := by
  apply Fin.ext
  rw [Fin.val_neg]
  by_cases h : x = 0
  · simp [opposite,h]
  have h' : x.val ≠ 0 := fun he => h (Fin.ext he)
  simp [opposite,h,h']

theorem signed_eq (s t : Bool) (x : Fin (q+1)) :
    signed s t x = (if s then -1 else 1) * x * (if t then -1 else 1) := by
  cases s <;> cases t <;> simp [signed,opposite_eq]

theorem backSub0_eq (h : q ≤ 4) (x : Fin (q+1)) :
    backSub0 h x = -x := by
  have he : residue h (dot0 x 0) = x := by
    rw [residue0]
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.isLt]
  rw [backSub0,opposite_eq,he]

theorem backSub1_eq (h : q ≤ 4) (x a1 b1 : Fin (q+1)) :
    backSub1 h x a1 b1 = -x - a1*b1 := by
  have he : residue h (dot1 x 0 a1 b1) = x + a1*b1 := by
    rw [residue1]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_mul,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod]
  rw [backSub1,opposite_eq,he]
  ring

theorem backSub2_eq (h : q ≤ 4) (x a1 b1 a2 b2 : Fin (q+1)) :
    backSub2 h x a1 b1 a2 b2 = -x - a1*b1 - a2*b2 := by
  have he : residue h (dot2 x 0 a1 b1 a2 b2) = x + a1*b1 + a2*b2 := by
    rw [residue2]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_mul,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod,Nat.mod_add_mod]
  rw [backSub2,opposite_eq,he]
  ring

theorem backSub3_eq (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 : Fin (q+1)) :
    backSub3 h x a1 b1 a2 b2 a3 b3 = -x - a1*b1 - a2*b2 - a3*b3 := by
  have he : residue h (dot3 x 0 a1 b1 a2 b2 a3 b3) = x + a1*b1 + a2*b2 + a3*b3 := by
    rw [residue3]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_mul,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod,Nat.mod_add_mod]
  rw [backSub3,opposite_eq,he]
  ring

theorem backSub4_eq (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 : Fin (q+1)) :
    backSub4 h x a1 b1 a2 b2 a3 b3 a4 b4 = -x - a1*b1 - a2*b2 - a3*b3 - a4*b4 := by
  have he : residue h (dot4 x 0 a1 b1 a2 b2 a3 b3 a4 b4) = x + a1*b1 + a2*b2 + a3*b3 + a4*b4 := by
    rw [residue4]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_mul,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod,Nat.mod_add_mod]
  rw [backSub4,opposite_eq,he]
  ring

theorem backSub5_eq (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Fin (q+1)) :
    backSub5 h x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 = -x - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 := by
  have he : residue h (dot5 x 0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5) = x + a1*b1 + a2*b2 + a3*b3 + a4*b4 + a5*b5 := by
    rw [residue5]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_mul,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod,Nat.mod_add_mod]
  rw [backSub5,opposite_eq,he]
  ring

theorem backSub6_eq (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Fin (q+1)) :
    backSub6 h x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = -x - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 := by
  have he : residue h (dot6 x 0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) = x + a1*b1 + a2*b2 + a3*b3 + a4*b4 + a5*b5 + a6*b6 := by
    rw [residue6]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_mul,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod,Nat.mod_add_mod]
  rw [backSub6,opposite_eq,he]
  ring

theorem backSub7_eq (h : q ≤ 4) (x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : Fin (q+1)) :
    backSub7 h x a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 = -x - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7 := by
  have he : residue h (dot7 x 0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7) = x + a1*b1 + a2*b2 + a3*b3 + a4*b4 + a5*b5 + a6*b6 + a7*b7 := by
    rw [residue7]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_mul,Fin.val_zero,Nat.add_zero,Nat.add_mod_mod,Nat.mod_add_mod]
  rw [backSub7,opposite_eq,he]
  ring

end UnitriangularModularDiameter.Exact.Frames
