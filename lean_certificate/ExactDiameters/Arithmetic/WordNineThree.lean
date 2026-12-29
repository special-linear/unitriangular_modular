module

public import ExactDiameters.Arithmetic.WordDigits
public import ExactDiameters.Arithmetic.ProductsNine

/-! # Word arithmetic for size 9 modulo 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem ternary_row (b u : E 2) :
    ternaryProducts.row b u = (products 2).row b u := by
  have hm : 2+1 ≤ 5 := by decide
  have h : (products 2).row b u < UInt64.size := by
    rw [(product_laws _).row]
    exact ((model _).row_lt _).trans (by decide)
  simp only [ternaryProducts,wordRow,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,dot6_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem ternary_block (b u : E 2) :
    ternaryProducts.block b u = (products 2).block b u := by
  have hm : 2+1 ≤ 5 := by decide
  have h : (products 2).block b u < UInt64.size := by
    rw [(product_laws _).block]
    exact ((model _).block_lt _).trans (by decide)
  simp only [ternaryProducts,wordBlock,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem ternary_col (b u : E 2) :
    ternaryProducts.col b u = (products 2).col b u := by
  have hm : 2+1 ≤ 5 := by decide
  have h : (products 2).col b u < UInt64.size := by
    rw [(product_laws _).col]
    exact ((model _).col_lt _).trans (by decide)
  simp only [ternaryProducts,wordCol,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,dot6_spec hm,dot7_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem ternary_mul (b u : E 2) :
    ternaryProducts.mul b u = (products 2).mul b u := by
  simp only [ternaryProducts,wordMul,residue0,residue1,residue2,residue3,residue4,residue5,residue6,residue7]
  rfl

theorem ternary_laws : Relay.Agrees (ops 2) ternaryProducts where
  row b u := (ternary_row b u).trans ((product_laws _).row b u)
  block b u := (ternary_block b u).trans ((product_laws _).block b u)
  col b u := (ternary_col b u).trans ((product_laws _).col b u)
  mul b u := (ternary_mul b u).trans ((product_laws _).mul b u)
  join := (product_laws _).join

end UnitriangularModularDiameter.Exact.Frames.SizeNine
