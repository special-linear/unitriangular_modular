module

public meta import FixedModulusAsymptotics.Upper.Radix.DigitBook
public import FixedModulusAsymptotics.Upper.Radix.DigitBook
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

def localData := Local.read (include_str "../../certificates/P5-local.txt")

def book := Book.read localData (include_str "../../certificates/P5-states.txt")

theorem labels : localData.Labels := by unfold Local.Labels; native_decide
theorem programs : localData.Programs := by unfold Local.Programs; native_decide
theorem closed : book.valid = true := by native_decide

end P5

end Radix

end UnitriangularModularDiameter.FixedModulus
