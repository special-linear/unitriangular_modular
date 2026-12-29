module

public meta import FixedModulusAsymptotics.Upper.Ternary.Chain.Bellman
public import FixedModulusAsymptotics.Upper.Ternary.Chain.Bellman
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

namespace Ternary

namespace Chain

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three Pending

open Conflict Pending.Graph


theorem averageS : ∀ j : Depth, ∀ m : Count, ∀ p h : Bool, ∀ D A : R, ∀ b : Bool,
    let s : State := ⟨m,p,h,D⟩
    s.ok → stepS j s A b ≤ X + credit (bump j) s true := by native_decide

theorem averageD : ∀ j : Depth, ∀ m : Count, ∀ p : Bool, ∀ D A : R,
    let s : State := ⟨m,p,false,D⟩
    stepD j s A ≤ X + Y + credit 0 s true := by native_decide

theorem averageA : ∀ j : Depth, ∀ m : Count, ∀ p h : Bool, ∀ D A : R,
    let s : State := ⟨m,p,h,D⟩
    s.ok → priceA j s A ≤ directA j s := by native_decide

theorem averageSD : ∀ j : Depth, ∀ m : Count, ∀ p h : Bool, ∀ D A C : R,
    let s : State := ⟨m,p,h,D⟩
    s.ok → stepSD j s A C ≤ 2*X + Y + credit 1 s true := by native_decide

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
