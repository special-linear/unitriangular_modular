module

public import ExactDiameters.Six.Scans.DirectArithmetic

/-! # Reduction of the product tests to the verified word search -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Direct

set_option autoImplicit false

variable {q t budget target : ℕ} {a : ByteArray} {c : Chart} {ps : Plans q}
    {g : E q} {keys : List ℕ}

private theorem col_mul {x y : E q} (h : col x = col y) (u : E q) :
    col (mul u x) = col (mul u y) := by
  simp only [col,push_inj] at h
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := h
  simp only [col,mul,h0,h1,h2,h3,h4]

theorem fast_eq (hv : every (clears ps) (count q) = true) (c : Chart)
    (a : ByteArray) (budget : ℕ) (g : E q) :
    fast ps c a budget g = short ps c a g budget 0 := by
  have hh := every_spec hv _ (col_lt g)
  simp only [clears,Bool.and_eq_true,beq_iff_eq] at hh
  have he : atN ps (col g) = get ps (col g) := by
    simp [atN,get,Nat.mod_eq_of_lt (col_lt g),getElem!_pos, col_lt]
  have h₁ := (col_mul hh.1.1.symm _).trans hh.1.2
  have h₂ := (col_mul hh.1.1.symm _).trans hh.2
  simp only [fast,short,price_eq,he,h₁,h₂,beq_self_eq_true,Bool.true_and,
    Nat.not_lt_zero,decide_false,Bool.false_or]

theorem quick_eq (hv : every (clears ps) (count q) = true) (c : Chart)
    (a : ByteArray) (budget : ℕ) (g : E q) :
    quick ps c a budget g = test ps c a g budget 0 := by
  simp only [quick,test,fast_eq hv]

theorem close_eq (hv : every (clears ps) (count q) = true) (c : Chart)
    (a : ByteArray) (budget : ℕ) (g : E q) :
    close ps c a budget g = solves ps c a g budget 1 := by
  simp only [close,quick_eq hv,solves]

theorem finish_eq (hv : every (clears ps) (count q) = true) (c : Chart)
    (a : ByteArray) (keys : List ℕ) (target : ℕ) (g : E q) :
    finish ps c a keys target g = tryFull ps c a keys target g := by
  simp only [finish,tryFull,close_eq hv]

end UnitriangularModularDiameter.Exact.FoldedSix.Direct
