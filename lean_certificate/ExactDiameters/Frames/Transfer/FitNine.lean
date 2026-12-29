module

public import ExactDiameters.Frames.Reduction.FrameFit
public import ExactDiameters.Arithmetic.ProductsEight
public import ExactDiameters.Arithmetic.ProductsNine

/-! # Leading square in size 9 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

theorem adjacent_fits (q : ℕ) :
    Relay.Fits (SizeEight.model q) (model q) (adjacent q) where
  zero := by intro b; rfl
  eta := by
    intro g hg
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col (b := g) hg
    cases g
    simp_all only [adjacent]
  same := by
    intro g
    apply SizeEight.pack_injective
    change SizeEight.pack (leading (decode g)) = SizeEight.pack (SizeEight.decode _)
    rw [SizeEight.pack_decode]
    rfl

end UnitriangularModularDiameter.Exact.Frames.SizeNine
