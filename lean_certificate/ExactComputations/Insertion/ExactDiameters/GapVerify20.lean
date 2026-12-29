module

public import ExactDiameters.GapData
meta import ExactDiameters.GapData
meta import ExactDiameters.MiddleWords

/-! # Checking outer triples and corner residues modulo 20 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

theorem check20 : verify 20 3 Insertion.words20 = true := by native_decide

end UnitriangularModularDiameter.Exact.GapSearch
