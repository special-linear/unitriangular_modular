module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Play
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


/-! Index the continuation prices by the number of singletons before
the next double, capped at four. The terminal run uses the row for four
singletons. This avoids conditioning on the previous double. -/
abbrev Depth := Fin 5
abbrev Count := Fin 3

def bump (j : Depth) : Depth := ⟨min (j.val+1) 4,by omega⟩
def mark (j : Count) : Count := ⟨min (j.val+1) 2,by omega⟩

def book : Array (Array ℤ) := #[
  #[-6489123,-25718286,-25718286,-22341612,-47499962,-37825369,-56765581,
    -6489123,-25718286,-25718286,-22341612,-47499962,-37825369,-56765581],
  #[-517286,-24405093,-28075771,-17914551,-45852207,-33843919,-56185424,
    -517286,-24405093,-38543839,-17914551,-48678008,-33843919,-53980669],
  #[371185,-23978832,-29183445,-17111785,-46781302,-31645439,-56082283,
    371185,-23978832,-35283873,-17111785,-45699441,-31645439,-52155978],
  #[-31423,-24240367,-29223186,-16850942,-46050628,-30403363,-55339630,
    -31423,-24240367,-34909392,-16850942,-44927235,-30403363,-51371792],
  #[0,-24262474,-29276226,-16797348,-45897557,-30276115,-55163176,
    0,-24262474,-35056622,-16797348,-44733296,-30276115,-51154470]]

def val (j : Depth) (i : ℕ) : ℚ := ((book[j.val]?.getD #[])[i]?.getD 0 : ℤ) / (100000000:ℚ)

structure State where
  m : Count
  pending : Bool
  adj : Bool
  D : R

def State.index (s : State) (touch : Bool) : ℕ :=
  (if s.pending then
    (if s.m = 0 ∧ s.D = 0 then 1 else partner s.m)
   else Ternary.empty s.m) + (if touch && s.adj then 7 else 0)

def credit (j : Depth) (s : State) (touch : Bool) := val j (s.index touch)

def State.ok (s : State) : Prop := s.adj → s.pending ∧ (s.m = 0 → s.D ≠ 0)
instance (s : State) : Decidable s.ok := by unfold State.ok; infer_instance

/-- x is the f-evaluation. y is the g-evaluation offset by the base
of the postponed choices. A is the pending test on the original column. -/
def shift (s : State) (A x y : R) :=
  if x = 0 ∨ s.m = 0 then 0 else
    if s.m = 1 ∧ y = 0 then
      if -x + (A-x*(s.D+1)) = 0 then -1 else 1
    else x*y

def second (s : State) (A x y : R) := y - x*shift s A x y
def coeff (s : State) (A x y : R) := A - x*(s.D+shift s A x y)

def resets (s : State) (x y : R) : Count :=
  if x = 0 then if y = 0 then s.m else mark s.m else 0

def hit (s : State) (ban : Bool) (A x y : R) :=
  s.pending && (s.adj || (!ban && decide (second s A x y + coeff s A x y ≠ 0)))

def back (s : State) : ℚ := if s.adj then beta else 0

def fee (s : State) (ban : Bool) (A x y : R) : ℚ :=
  if second s A x y = 0 then back s else
  if hit s ban A x y then beta else 1-beta

def change (s : State) (ban : Bool) (A x y : R) : State :=
  let m := resets s x y
  if second s A x y = 0 then
    ⟨m,s.pending,false,
      if x = 0 then s.D else if s.m = 0 then -s.D-A*x else 0⟩
  else if hit s ban A x y then ⟨m,false,false,0⟩
  else ⟨m,true,true,x*second s A x y⟩

def forget (s : State) : State := ⟨s.m,s.pending,false,0⟩
def clear : State := ⟨2,false,false,0⟩

def feeD (s : State) (A x y : R) :=
  if x = 0 then back s + if y = 0 then 0 else 1 else
    beta + fee s false A x y

def changeD (s : State) (A x y : R) :=
  if x = 0 then if y = 0 then forget s else clear else forget (change s false A x y)

/-- Average over one pair of fresh evaluations. -/
def draw9 (f : R → R → ℚ) := mean3 fun x => mean3 (f x)

def directA (j : Depth) (s : State) :=
  worst (s.index true) fun row => price (s.index true) true 0 row 0
    (fun i _ => val j (if i=2 then 1 else i))

def feeZ (s : State) (A C x y z : R) :=
  if second s A x y = 0 then back s + 1
  else if s.pending && s.adj then 1 + beta
  else if s.pending && decide (second s A x y + coeff s A x y ≠ 0 ∨ z + C ≠ 0) then 1+2*beta
  else 2

def stepS (j : Depth) (s : State) (A : R) (touch : Bool) :=
  draw9 fun x y => fee s false A x y + credit j (change s false A x y) touch

def stepD (j : Depth) (s : State) (A : R) :=
  draw9 fun x y => feeD s A x y + credit j (changeD s A x y) false

def half (f : R → ℚ) := (f 1+f (-1))/2

def stepSD (j : Depth) (s : State) (A C : R) :=
  draw9 fun x y =>
    let z := change s true A x y
    (6*(fee s false A x y + directA j (change s false A x y)) +
      (fee s true A x y + back z + credit j (forget z) false) +
      2*(half (feeZ s A C x y) + credit j clear false))/9

def priceA (j : Depth) (s : State) (A : R) :=
  half fun x => mean3 fun y => feeD s A x y + credit j (changeD s A x y) false

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
