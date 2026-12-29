module

public import ExactDiameters.Arithmetic.WordSolve
public import ExactDiameters.Arithmetic.WordEightFive

/-! # Equivalence of the coordinate operations in size 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem quinary_row_code (b : E 4) :
    rowCode b = (ops 4).row b := by
  have h : (ops 4).row b < UInt64.size :=
    ((model _).row_lt _).trans (by decide)
  simp only [rowCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem quinary_block_code (b : E 4) :
    blockCode b = (ops 4).block b := by
  have h : (ops 4).block b < UInt64.size :=
    ((model _).block_lt _).trans (by decide)
  simp only [blockCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem quinary_col_code (b : E 4) :
    columnCode b = (ops 4).col b := by
  have h : (ops 4).col b < UInt64.size :=
    ((model _).col_lt _).trans (by decide)
  simp only [columnCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem quinary_substitution (b : E 4) :
    wordInverse (by decide) b = inv b := by
  simp only [wordInverse,backSub0_eq,backSub1_eq,backSub2_eq,backSub3_eq,backSub4_eq,backSub5_eq,backSub6_eq]
  rfl

theorem quinary_sign (s : ℕ) (b : E 4) : wordSign s b = flip s b := by
  simp only [wordSign,signed_eq,flip,sign,Bool.false_eq_true,↓reduceIte,mul_one]

theorem quinary_ops_eq : quinaryOps = ops 4 := by
  have hcol : @columnCode 4 = (ops 4).col := funext quinary_col_code
  have hrow : @rowCode 4 = (ops 4).row := funext quinary_row_code
  have hblock : @blockCode 4 = (ops 4).block := funext quinary_block_code
  have hi : @wordInverse 4 (by decide) = inv := funext quinary_substitution
  have hs : @wordSign 4 = flip := funext fun s => funext (quinary_sign s)
  have hm : quinaryProducts.mul = (ops 4).mul := funext fun b => funext (quinary_laws.mul b)
  simp only [quinaryOps,hcol,hrow,hblock,hi,hs,hm]
  rfl

end UnitriangularModularDiameter.Exact.Frames.SizeEight
