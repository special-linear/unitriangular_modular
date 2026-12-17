module

public meta import FixedModulusAsymptotics.Act
public import FixedModulusAsymptotics.Act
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

namespace Sweep

open Binary Finset


namespace Three

open Track

instance prime : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev R := ZMod 3

theorem unit : Rule 3 := by unfold Rule; native_decide

def nz (r : R) : ℕ := if r = 0 then 0 else 1

/-- An edge that guarantees at least one saving on its two endpoints.
The scalar t measures the contribution of the right endpoint to the
left after propagating the intermediate zero columns. -/
def good (x y t : R) : ℕ := if x ≠ 0 ∧ y ≠ 0 ∧ y+x*t ≠ 0 then 1 else 0
def bonus (h x u : R) : ℕ := if x ≠ 0 ∧ h+x*u ≠ 0 then 1 else 0

def ok (x y : R) :=
  if x = 0 then y = 0 else y ≠ 0

instance (x y : R) : Decidable (ok x y) := by unfold ok; infer_instance

/-- M3.2 in scaled units. The phase and the two row
entries are expressed before normalizing the pivot.
At a conflict the two choices of v transmit distinct offsets across
a good edge. A common zero preserves a nonzero offset. -/
theorem choice : ∀ (a h x y u t z : R) (active : Bool),
    a*a=1 → (active = false → y = 0) →
    ∃ b v : R, b*b = 1 ∧ ok h (y-b*(h+v*y)) ∧ (h ≠ 0 → h+v*y ≠ 0) ∧
      2*(fee b a v + charge 1 (z+v) + nz h) + good x y t +
        (if active then bonus h y z else bonus h x (u+z*t)) ≤
        6+2*nz y+bonus (h+v*y) x (u+v*t) := by
  native_decide

open Paths

theorem sign (x : R) (h : x ≠ 0) : EitherSign x 1 := by revert x; unfold EitherSign; native_decide

theorem realize (h y : R) (hy : ok h y) {b : R} (hb : h ≠ 0 → b ≠ 0) :
    Flow 3 [nz b] [nz h] 0 y (nz h) := by
  by_cases hh : h = 0
  · have he : y = 0 := by simpa [ok,hh] using hy
    rw [he,show nz h = 0 by simp [nz,hh]]
    exact .mark (Or.inl (by decide)) .stop
  have he : y ≠ 0 := by simpa [ok,hh] using hy
  rw [show nz h = 1 by simp [nz,hh],show nz b = 1 by simp [nz,hb hh]]
  have hs : EitherSign y ((1 : ℕ) : R) := by simpa using sign y he
  refine Flow.tap (z := y) hs ?_
  rw [zero_add]
  exact .mark hs .stop

theorem zero : ∀ r : R, pen r + nz r = 2 := by native_decide

end Three

end Sweep

end UnitriangularModularDiameter.FixedModulus
