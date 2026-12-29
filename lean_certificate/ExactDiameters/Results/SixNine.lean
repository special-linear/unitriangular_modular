module

public import ExactDiameters.Six.Scans.SieveCover
public import ExactDiameters.NineLabels
public import ExactDiameters.NineEdge
public import ExactDiameters.NineTen
public import ExactDiameters.NineEleven
public import ExactDiameters.Representatives
meta import ExactDiameters.Representatives
public import ExactDiameters.ProductChecks
public import ExactDiameters.Lower

/-! # Exact diameter in size six modulo nine -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

open FoldedSix

theorem cover_6_mod_9 : Covers 5 9 28 (representativeKeys 6 9) := by
  have hk : representativeKeys 6 9 = [91615290664612,91615292024927,92368419915856,99233915938952] := by native_decide
  rw [hk]
  apply Sieve.cover_mixed labels9 (by decide) (by decide)
    (append_checks nineEdge nineTen) nineEleven
  intro t hl hu
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil]
  omega

theorem upper_6_mod_9 : diameter 5 9 ≤ 27 :=
  diameter_le_of_cover cover_6_mod_9 products_6_mod_9

theorem diameter_6_mod_9 : diameter 5 9 = 27 :=
  le_antisymm upper_6_mod_9 lower_6_mod_9

end UnitriangularModularDiameter.Exact
