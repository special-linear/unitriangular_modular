module

public meta import FixedModulusAsymptotics.GridCheck
public import FixedModulusAsymptotics.GridCheck
public meta import FixedModulusAsymptotics.W8m8
public import FixedModulusAsymptotics.W8m8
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


namespace Row8

theorem tests : book.pass = true := by native_decide

end Row8

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
