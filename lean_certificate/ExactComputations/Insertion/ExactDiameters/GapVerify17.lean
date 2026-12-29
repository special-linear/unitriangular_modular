module

public import ExactDiameters.GapData
meta import ExactDiameters.GapData
meta import ExactDiameters.MiddleWords

/-! # Checking outer triples and corner residues modulo 17 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

theorem check17 : verify 17 3 Insertion.words17 = true := by native_decide

end UnitriangularModularDiameter.Exact.GapSearch
