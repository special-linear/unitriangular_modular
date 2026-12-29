module

public import ExactDiameters.Frames.Transfer.FitNine
public import ExactDiameters.Frames.Reduction.FrameGrid
meta import ExactDiameters.Frames.Models.FrameNineModel
import Mathlib.Tactic.FinCases

/-! # Diagonal signs on a leading square of size 8 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 32768

theorem compatible (q : ℕ) :
    Relay.Cluster.Compatible (SizeEight.ops q) (ops q) (adjacent q) := by
  intro i hi b
  have he : i.testBit 7 = false := by
    have hh : ∀ t : Fin 128, t.val.testBit 7 = false := by decide
    exact hh ⟨i,hi⟩
  simp [adjacent,ops,SizeEight.ops,flip,SizeEight.flip,he,sign,SizeEight.sign]

theorem all_signs (q : ℕ) : Relay.AllSigns (model q) := by
  intro s
  have enum : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Fin 2, ∃ i : Fin 256,
      colors i.val 0 = unit (a0 == 1) ∧
      colors i.val 1 = unit (a1 == 1) ∧
      colors i.val 2 = unit (a2 == 1) ∧
      colors i.val 3 = unit (a3 == 1) ∧
      colors i.val 4 = unit (a4 == 1) ∧
      colors i.val 5 = unit (a5 == 1) ∧
      colors i.val 6 = unit (a6 == 1) ∧
      colors i.val 7 = unit (a7 == 1) := by native_decide
  have ex (i : Fin 8) : ∃ b : Fin 2, unit (b == 1) = s i := by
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
  obtain ⟨a7,ha7⟩ := ex 7
  obtain ⟨j,h0,h1,h2,h3,h4,h5,h6,h7⟩ := enum a0 a1 a2 a3 a4 a5 a6 a7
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
  · exact h7.trans ha7

end UnitriangularModularDiameter.Exact.Frames.SizeNine
