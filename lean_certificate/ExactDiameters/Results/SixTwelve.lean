module

public import ExactDiameters.Six.Scans.ThinCover
public import ExactDiameters.Six.Scans.TableScan
public import ExactDiameters.TwelveLabels
public import ExactDiameters.TwelveCenter
public import ExactDiameters.TwelveOuter
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
meta import SixPacked
public import ExactDiameters.ProductChecks
public import ExactDiameters.Lower

/-! # Exact diameter in size six modulo twelve -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open FoldedSix

theorem cover_6_mod_12 : Covers 5 12 35 (representativeKeys 6 12) := by
  have hk : representativeKeys 6 12 = Packed.keys12 := by native_decide
  rw [hk]
  apply Packed.Thin.combined (by decide) (by decide)
    (Packed.append_checks Packed.checked_low12 Packed.checked_center12) (Packed.Tables.check_sound Packed.checked_outer12)
  intro t hl hu
  have hb : ∀ i : Fin 18, 9 ≤ i.val → ∃ j : Fin 4, (i.val,j.val) ∈ (Packed.low12 ++
      Packed.center12) ++ Packed.outer12 := by decide
  obtain ⟨j,hj⟩ := hb ⟨t,by omega⟩ (by dsimp only; omega)
  exact ⟨j.val,hj⟩

theorem upper_6_mod_12 : diameter 5 12 ≤ 34 :=
  diameter_le_of_cover cover_6_mod_12 products_6_mod_12

theorem diameter_6_mod_12 : diameter 5 12 = 34 :=
  le_antisymm upper_6_mod_12 lower_6_mod_12

end UnitriangularModularDiameter.Exact
