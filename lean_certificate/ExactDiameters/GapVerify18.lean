module

public import ExactDiameters.GapData
meta import ExactDiameters.GapData
meta import ExactDiameters.MiddleWords

/-! # Checking outer triples and corner residues modulo 18 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

theorem check18 : verify 18 3 Insertion.words18 = true := by native_decide

end UnitriangularModularDiameter.Exact.GapSearch
