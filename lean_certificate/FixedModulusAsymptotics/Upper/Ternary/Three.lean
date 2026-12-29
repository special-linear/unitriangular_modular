module

public import FixedModulusAsymptotics.Upper.Sweeps.Act

/-! # Scalars and the support indicator for ternary sweeps -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Sweep.Three

instance prime : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev R := ZMod 3

def nz (r : R) : ℕ := if r = 0 then 0 else 1

end UnitriangularModularDiameter.FixedModulus.Sweep.Three
