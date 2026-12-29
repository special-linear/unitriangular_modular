module

public import SixTables
meta import SixTables

/-! # Column coverage in size six modulo eleven for cost 12 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Direct

set_option autoImplicit false

set_option maxHeartbeats 0 in
theorem elevenHigh : Packed.Tables.check 10 23 31 14 3 45218
    [1898838770734328,1898864708158984,1898865351235661,1898890645640785,1905454705993470,1933389778250563,1933410999837025,1933413357784716,1933698883982112,1936840871821498,1971025624504613,1972218870170609,2006664724824281,2053819547720748] [(12,1)] = true := by native_decide

end UnitriangularModularDiameter.Exact.FoldedSix.Direct
