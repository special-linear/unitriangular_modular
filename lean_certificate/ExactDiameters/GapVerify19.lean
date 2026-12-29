module

public import ExactDiameters.GapData
meta import ExactDiameters.GapData
meta import ExactDiameters.MiddleWords

/-! # Checking outer triples and corner residues modulo 19 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

theorem check19 : verify 19 3 Insertion.words19 = true := by native_decide

end UnitriangularModularDiameter.Exact.GapSearch
