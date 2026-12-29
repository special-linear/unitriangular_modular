module

public meta import FixedModulusAsymptotics.Lower.Discretization.GridCheck
public import FixedModulusAsymptotics.Lower.Discretization.GridCheck
public meta import FixedModulusAsymptotics.Lower.Witnesses.W8m10
public import FixedModulusAsymptotics.Lower.Witnesses.W8m10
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

theorem tests : book.pass = true := by native_decide

end Row10

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
