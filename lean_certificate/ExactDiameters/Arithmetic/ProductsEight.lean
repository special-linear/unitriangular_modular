module

public import FrameProducts
public import ExactDiameters.Frames.Reduction.FramePrice
public import ExactDiameters.Frames.Models.FrameEightModel
meta import ExactDiameters.Frames.Models.FrameEightModel
import Mathlib.Tactic.FinCases

/-! # Coordinate products in size 8 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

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

theorem all_signs (q : ℕ) : Relay.AllSigns (model q) := by
  intro s
  have enum : ∀ a0 a1 a2 a3 a4 a5 a6 : Fin 2, ∃ i : Fin 128,
      colors i.val 0 = unit (a0 == 1) ∧
      colors i.val 1 = unit (a1 == 1) ∧
      colors i.val 2 = unit (a2 == 1) ∧
      colors i.val 3 = unit (a3 == 1) ∧
      colors i.val 4 = unit (a4 == 1) ∧
      colors i.val 5 = unit (a5 == 1) ∧
      colors i.val 6 = unit (a6 == 1) := by native_decide
  have ex (i : Fin 7) : ∃ b : Fin 2, unit (b == 1) = s i := by
    rcases Int.units_eq_one_or (s i) with h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
  obtain ⟨a0,ha0⟩ := ex 0
  obtain ⟨a1,ha1⟩ := ex 1
  obtain ⟨a2,ha2⟩ := ex 2
  obtain ⟨a3,ha3⟩ := ex 3
  obtain ⟨a4,ha4⟩ := ex 4
  obtain ⟨a5,ha5⟩ := ex 5
  obtain ⟨a6,ha6⟩ := ex 6
  obtain ⟨j,h0,h1,h2,h3,h4,h5,h6⟩ := enum a0 a1 a2 a3 a4 a5 a6
  refine ⟨j.val,j.isLt,?_⟩
  funext i
  fin_cases i
  · exact h0.trans ha0
  · exact h1.trans ha1
  · exact h2.trans ha2
  · exact h3.trans ha3
  · exact h4.trans ha4
  · exact h5.trans ha5
  · exact h6.trans ha6

end UnitriangularModularDiameter.Exact.Frames.SizeEight
