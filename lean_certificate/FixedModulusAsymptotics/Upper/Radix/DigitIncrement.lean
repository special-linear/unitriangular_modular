module

public meta import FixedModulusAsymptotics.Upper.Radix.DigitGraph
public import FixedModulusAsymptotics.Upper.Radix.DigitGraph
public meta import FixedModulusAsymptotics.Upper.Radix.DigitCheck
public import FixedModulusAsymptotics.Upper.Radix.DigitCheck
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


namespace Radix

open Paths


namespace P5

theorem estimate : book.increment = true := by native_decide

end P5

end Radix

end UnitriangularModularDiameter.FixedModulus
