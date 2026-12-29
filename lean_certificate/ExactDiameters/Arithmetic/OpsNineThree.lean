module

public import ExactDiameters.Arithmetic.WordSolve
public import ExactDiameters.Arithmetic.WordNineThree

/-! # Equivalence of the coordinate operations in size 9 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem ternary_row_code (b : E 2) :
    rowCode b = (ops 2).row b := by
  have h : (ops 2).row b < UInt64.size :=
    ((model _).row_lt _).trans (by decide)
  simp only [rowCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem ternary_block_code (b : E 2) :
    blockCode b = (ops 2).block b := by
  have h : (ops 2).block b < UInt64.size :=
    ((model _).block_lt _).trans (by decide)
  simp only [blockCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem ternary_col_code (b : E 2) :
    columnCode b = (ops 2).col b := by
  have h : (ops 2).col b < UInt64.size :=
    ((model _).col_lt _).trans (by decide)
  simp only [columnCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem ternary_substitution (b : E 2) :
    wordInverse (by decide) b = inv b := by
  simp only [wordInverse,backSub0_eq,backSub1_eq,backSub2_eq,backSub3_eq,backSub4_eq,backSub5_eq,backSub6_eq,backSub7_eq]
  rfl

theorem ternary_sign (s : ℕ) (b : E 2) : wordSign s b = flip s b := by
  simp only [wordSign,signed_eq,flip,sign,Bool.false_eq_true,↓reduceIte,mul_one]

theorem ternary_ops_eq : ternaryOps = ops 2 := by
  have hcol : @columnCode 2 = (ops 2).col := funext ternary_col_code
  have hrow : @rowCode 2 = (ops 2).row := funext ternary_row_code
  have hblock : @blockCode 2 = (ops 2).block := funext ternary_block_code
  have hi : @wordInverse 2 (by decide) = inv := funext ternary_substitution
  have hs : @wordSign 2 = flip := funext fun s => funext (ternary_sign s)
  have hm : ternaryProducts.mul = (ops 2).mul := funext fun b => funext (ternary_laws.mul b)
  simp only [ternaryOps,hcol,hrow,hblock,hi,hs,hm]
  rfl

end UnitriangularModularDiameter.Exact.Frames.SizeNine
