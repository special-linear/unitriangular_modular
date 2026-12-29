module

public import ExactDiameters.Frames.Reduction.FrameFit
public import ExactDiameters.Arithmetic.ProductsSeven
public import ExactDiameters.Arithmetic.ProductsEight

/-! # Leading square in size 8 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

set_option autoImplicit false

theorem adjacent_fits (q : ℕ) :
    Relay.Fits (SizeSeven.model q) (model q) (adjacent q) where
  zero := by intro b; rfl
  eta := by
    intro g hg
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := zero_col (b := g) hg
    cases g
    simp_all only [adjacent]
  same := by
    intro g
    apply SizeSeven.pack_injective
    change SizeSeven.pack (leading (decode g)) = SizeSeven.pack (SizeSeven.decode _)
    rw [SizeSeven.pack_decode]
    rfl

end UnitriangularModularDiameter.Exact.Frames.SizeEight
