module

public import QuarticWords
public import ExactDiameters.Arithmetic.WordSolve
public import ExactDiameters.Arithmetic.ProductsSeven
public import ExactDiameters.Arithmetic.ProductsEight

/-! # Compatibility of the arithmetic in the modulus-four scans -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

private theorem arithmetic_ext {E : Type} {v u : Relay.Arithmetic E}
    (hr : ∀ b g, v.row b g = u.row b g) (hb : ∀ b g, v.block b g = u.block b g)
    (hc : ∀ b g, v.col b g = u.col b g) (hm : ∀ b g, v.mul b g = u.mul b g) : v = u := by
  cases v
  cases u
  simp only [Relay.Arithmetic.mk.injEq]
  exact ⟨funext fun b => funext (hr b),funext fun b => funext (hb b),
    funext fun b => funext (hc b),funext fun b => funext (hm b)⟩

namespace SizeSeven

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem mod_four_row (b u : E 3) :
    modFourProducts.row b u = (products 3).row b u := by
  have hm : 3+1 ≤ 5 := by decide
  have h : (products 3).row b u < UInt64.size := by
    rw [(product_laws _).row]
    exact ((model _).row_lt _).trans (by decide)
  simp only [modFourProducts,wordRow,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_block (b u : E 3) :
    modFourProducts.block b u = (products 3).block b u := by
  have hm : 3+1 ≤ 5 := by decide
  have h : (products 3).block b u < UInt64.size := by
    rw [(product_laws _).block]
    exact ((model _).block_lt _).trans (by decide)
  simp only [modFourProducts,wordBlock,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_col (b u : E 3) :
    modFourProducts.col b u = (products 3).col b u := by
  have hm : 3+1 ≤ 5 := by decide
  have h : (products 3).col b u < UInt64.size := by
    rw [(product_laws _).col]
    exact ((model _).col_lt _).trans (by decide)
  simp only [modFourProducts,wordCol,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_mul (b u : E 3) :
    modFourProducts.mul b u = (products 3).mul b u := by
  simp only [modFourProducts,wordMul,residue0,residue1,residue2,residue3,residue4,residue5]
  rfl

theorem mod_four_products_eq : modFourProducts = products 3 :=
  arithmetic_ext mod_four_row mod_four_block mod_four_col mod_four_mul

open Fin.CommRing

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem mod_four_row_code (b : E 3) :
    rowCode b = (ops 3).row b := by
  have h : (ops 3).row b < UInt64.size :=
    ((model _).row_lt _).trans (by decide)
  simp only [rowCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_block_code (b : E 3) :
    blockCode b = (ops 3).block b := by
  have h : (ops 3).block b < UInt64.size :=
    ((model _).block_lt _).trans (by decide)
  simp only [blockCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_col_code (b : E 3) :
    columnCode b = (ops 3).col b := by
  have h : (ops 3).col b < UInt64.size :=
    ((model _).col_lt _).trans (by decide)
  simp only [columnCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_substitution (b : E 3) :
    wordInverse (by decide) b = inv b := by
  simp only [wordInverse,backSub0_eq,backSub1_eq,backSub2_eq,backSub3_eq,backSub4_eq,backSub5_eq]
  rfl

theorem mod_four_sign (s : ℕ) (b : E 3) : wordSign s b = flip s b := by
  simp only [wordSign,signed_eq,flip,sign,Bool.false_eq_true,↓reduceIte,mul_one]

theorem mod_four_ops_eq : modFourOps = ops 3 := by
  have hcol : @columnCode 3 = (ops 3).col := funext mod_four_col_code
  have hrow : @rowCode 3 = (ops 3).row := funext mod_four_row_code
  have hblock : @blockCode 3 = (ops 3).block := funext mod_four_block_code
  have hi : @wordInverse 3 (by decide) = inv := funext mod_four_substitution
  have hs : @wordSign 3 = flip := funext fun s => funext (mod_four_sign s)
  have hm : modFourProducts.mul = (ops 3).mul := funext fun b => funext fun c =>
    (mod_four_mul b c).trans ((product_laws 3).mul b c)
  simp only [modFourOps,hcol,hrow,hblock,hi,hs,hm]
  rfl

end SizeSeven

namespace SizeEight

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem mod_four_row (b u : E 3) :
    modFourProducts.row b u = (products 3).row b u := by
  have hm : 3+1 ≤ 5 := by decide
  have h : (products 3).row b u < UInt64.size := by
    rw [(product_laws _).row]
    exact ((model _).row_lt _).trans (by decide)
  simp only [modFourProducts,wordRow,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_block (b u : E 3) :
    modFourProducts.block b u = (products 3).block b u := by
  have hm : 3+1 ≤ 5 := by decide
  have h : (products 3).block b u < UInt64.size := by
    rw [(product_laws _).block]
    exact ((model _).block_lt _).trans (by decide)
  simp only [modFourProducts,wordBlock,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_col (b u : E 3) :
    modFourProducts.col b u = (products 3).col b u := by
  have hm : 3+1 ≤ 5 := by decide
  have h : (products 3).col b u < UInt64.size := by
    rw [(product_laws _).col]
    exact ((model _).col_lt _).trans (by decide)
  simp only [modFourProducts,wordCol,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,dot6_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_mul (b u : E 3) :
    modFourProducts.mul b u = (products 3).mul b u := by
  simp only [modFourProducts,wordMul,residue0,residue1,residue2,residue3,residue4,residue5,residue6]
  rfl

theorem mod_four_products_eq : modFourProducts = products 3 :=
  arithmetic_ext mod_four_row mod_four_block mod_four_col mod_four_mul

open Fin.CommRing

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem mod_four_row_code (b : E 3) :
    rowCode b = (ops 3).row b := by
  have h : (ops 3).row b < UInt64.size :=
    ((model _).row_lt _).trans (by decide)
  simp only [rowCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_block_code (b : E 3) :
    blockCode b = (ops 3).block b := by
  have h : (ops 3).block b < UInt64.size :=
    ((model _).block_lt _).trans (by decide)
  simp only [blockCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_col_code (b : E 3) :
    columnCode b = (ops 3).col b := by
  have h : (ops 3).col b < UInt64.size :=
    ((model _).col_lt _).trans (by decide)
  simp only [columnCode,← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem mod_four_substitution (b : E 3) :
    wordInverse (by decide) b = inv b := by
  simp only [wordInverse,backSub0_eq,backSub1_eq,backSub2_eq,backSub3_eq,backSub4_eq,backSub5_eq,backSub6_eq]
  rfl

theorem mod_four_sign (s : ℕ) (b : E 3) : wordSign s b = flip s b := by
  simp only [wordSign,signed_eq,flip,sign,Bool.false_eq_true,↓reduceIte,mul_one]

theorem mod_four_ops_eq : modFourOps = ops 3 := by
  have hcol : @columnCode 3 = (ops 3).col := funext mod_four_col_code
  have hrow : @rowCode 3 = (ops 3).row := funext mod_four_row_code
  have hblock : @blockCode 3 = (ops 3).block := funext mod_four_block_code
  have hi : @wordInverse 3 (by decide) = inv := funext mod_four_substitution
  have hs : @wordSign 3 = flip := funext fun s => funext (mod_four_sign s)
  have hm : modFourProducts.mul = (ops 3).mul := funext fun b => funext fun c =>
    (mod_four_mul b c).trans ((product_laws 3).mul b c)
  simp only [modFourOps,hcol,hrow,hblock,hi,hs,hm]
  rfl

end SizeEight

namespace Relay.Cluster

theorem wordCheck_eq (layers : Nat) (inner : List Nat) :
    wordCheck layers inner = check4 layers inner := by
  rw [wordCheck,SizeSeven.mod_four_ops_eq,SizeEight.mod_four_ops_eq,
    SizeSeven.mod_four_products_eq,SizeEight.mod_four_products_eq]
  rfl

end Relay.Cluster

end UnitriangularModularDiameter.Exact.Frames
