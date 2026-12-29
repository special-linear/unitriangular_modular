module

public import ExactDiameters.Arithmetic.WordDigits
public import ExactDiameters.Arithmetic.ProductsEight

/-! # Word arithmetic for size 8 modulo 5 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

set_option autoImplicit false

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem quinary_row (b u : E 4) :
    quinaryProducts.row b u = (products 4).row b u := by
  have hm : 4+1 ≤ 5 := by decide
  have h : (products 4).row b u < UInt64.size := by
    rw [(product_laws _).row]
    exact ((model _).row_lt _).trans (by decide)
  simp only [quinaryProducts,wordRow,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem quinary_block (b u : E 4) :
    quinaryProducts.block b u = (products 4).block b u := by
  have hm : 4+1 ≤ 5 := by decide
  have h : (products 4).block b u < UInt64.size := by
    rw [(product_laws _).block]
    exact ((model _).block_lt _).trans (by decide)
  simp only [quinaryProducts,wordBlock,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem quinary_col (b u : E 4) :
    quinaryProducts.col b u = (products 4).col b u := by
  have hm : 4+1 ≤ 5 := by decide
  have h : (products 4).col b u < UInt64.size := by
    rw [(product_laws _).col]
    exact ((model _).col_lt _).trans (by decide)
  simp only [quinaryProducts,wordCol,dot0_spec hm,dot1_spec hm,dot2_spec hm,dot3_spec hm,dot4_spec hm,dot5_spec hm,dot6_spec hm,
    ← UInt64.ofNat_mul,← UInt64.ofNat_add]
  exact UInt64.toNat_ofNat_of_lt' h

theorem quinary_mul (b u : E 4) :
    quinaryProducts.mul b u = (products 4).mul b u := by
  simp only [quinaryProducts,wordMul,residue0,residue1,residue2,residue3,residue4,residue5,residue6]
  rfl

theorem quinary_laws : Relay.Agrees (ops 4) quinaryProducts where
  row b u := (quinary_row b u).trans ((product_laws _).row b u)
  block b u := (quinary_block b u).trans ((product_laws _).block b u)
  col b u := (quinary_col b u).trans ((product_laws _).col b u)
  mul b u := (quinary_mul b u).trans ((product_laws _).mul b u)
  join := (product_laws _).join

end UnitriangularModularDiameter.Exact.Frames.SizeEight
