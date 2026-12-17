module

public import FixedModulusAsymptotics.TraceLimit
import FixedModulusAsymptotics.Energy

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Traces

set_option autoImplicit false

/-- The seven choices of transition weights (W9). -/
inductive Parameters : ℕ → ℝ → ℝ → Prop
  | row2 : Parameters 2 (51587/100000) (6/1000)
  | row5 : Parameters 5 (49315/100000) (25/1000)
  | row6 : Parameters 6 (47522/100000) (40/1000)
  | row7 : Parameters 7 (45634/100000) (55/1000)
  | row8 : Parameters 8 (44048/100000) (67/1000)
  | row9 : Parameters 9 (42939/100000) (75/1000)
  | row10 : Parameters 10 (41939/100000) (82/1000)

/-- Outstanding trace estimate, W1–W9. Using a lower endpoint in place of
the exact root in W2 only decreases each weight in the counting inequality. -/
theorem estimate {m : ℕ} {z y t : ℝ} (h : Parameters m z y) (ht : 0 < t)
    (ht' : t < 1) (hlee : lee m t ≤ y/(1-y)) : TraceBound m z y t := by
  sorry

end UnitriangularModularDiameter.FixedModulus.Traces
