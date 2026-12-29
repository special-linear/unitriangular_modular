module

public import FrameProducts
public import ExactDiameters.Frames.Reduction.FramePrice
public import ExactDiameters.Frames.Models.FrameNineModel
meta import ExactDiameters.Frames.Models.FrameNineModel
import Mathlib.Tactic.FinCases

/-! # Coordinate products in size 9 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768

theorem product_laws (q : ℕ) : Relay.Agrees (ops q) (products q) where
  row := by
    intro b g
    simp only [ops,products,row,mul,lineProduct,pushDigit,head,Fin.val_add,Fin.val_mul,
      Nat.add_mod_mod,Nat.mod_add_mod]
  block := by
    intro b g
    simp only [ops,products,block,mul,innerProduct,pushDigit,head,Fin.val_add,Fin.val_mul,
      Nat.add_mod_mod,Nat.mod_add_mod]
  col := by
    intro b g
    simp only [ops,products,col,mul,endProduct,pushDigit,head,Fin.val_add,Fin.val_mul,
      Nat.add_mod_mod,Nat.mod_add_mod]
  mul := by
    intro b g
    simp only [ops,products,mul,combine,E.mk.injEq]
    repeat' apply And.intro
    all_goals
      apply Fin.ext
      simp only [head,Fin.val_add,Fin.val_mul,Nat.add_mod_mod,Nat.mod_add_mod]
  join := by
    intro h r
    simp [ops,mul,join,head,dropDigit,zero]

end UnitriangularModularDiameter.Exact.Frames.SizeNine
