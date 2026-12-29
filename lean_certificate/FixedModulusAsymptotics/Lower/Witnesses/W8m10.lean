module

public meta import FixedModulusAsymptotics.Lower.Discretization.Grid
public import FixedModulusAsymptotics.Lower.Discretization.Grid
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Traces

namespace Path

open Finset

namespace Raw

set_option maxHeartbeats 600000


namespace Row10

def input : Input := ⟨41939,8200,210,950,1000,85⟩
def book : Book := ⟨input,parse (include_str "../../certificates/W9-10.txt")⟩
def vectors := parse (include_str "../../certificates/W8-10.txt")

theorem good : input.good := by unfold Input.good; decide
theorem ok : book.ok = true := by native_decide
theorem initial : all 8 (fun i => input.seed vectors (i+1) (book.size (i+1))) = true := by
  native_decide

end Row10

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
