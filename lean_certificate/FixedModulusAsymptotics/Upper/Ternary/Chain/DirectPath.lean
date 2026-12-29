module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.BellmanCheck
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Chain

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Conflict Pending.Graph


def tailCol (x : R) (z y : Col) := z-x • y
def advanceY (x t : R) (z y : Col) := y + t • tailCol x z y
def signOK (x t : R) := t ≠ 0 ∧ (x ≠ 0 → t = x)

/-- A direct sweep with the simultaneous action on the full tail.
The predicate on C specifies exactly the columns already traversed. -/
inductive Direct (f : Read) (B : Columns) (i : ℕ) (u U : Col) :
    List Col → List Col → Col → Col → (Columns → Prop) → Prop where
  | start : Direct f B i u U [] [] u U (fun _ => True)
  | push {l o y Y P} (d : Direct f B i u U l o y Y P) (z : Col) (t : R) (ht : signOK (f z) t) :
    Direct f B i u U (l++[z]) (o++[tailCol (f z) z y]) (advanceY (f z) t z y)
      (advanceY (f z) t (B (i+l.length)) Y)
      (fun C => P C ∧ C (i+l.length) = tailCol (f z) (B (i+l.length)) Y)

structure Tri (B : Columns) : Prop where
  diag : ∀ i, B i i = 1
  top : ∀ i k, i < k → B i k = 0

def Above (Y : Col) (j : ℕ) := ∀ k, j ≤ k → Y k = 0

theorem advanced {B : Columns} (hb : Tri B) {Y : Col} {j : ℕ} (h : Above Y j) (x t : R) :
    Above (advanceY x t (B j) Y) (j+1) := by
  intro k hk
  simp [advanceY,tailCol,h k (by omega),hb.top j k hk]

theorem advanced_diag {B : Columns} (hb : Tri B) {Y : Col} {j : ℕ}
    (h : Above Y j) (x t : R) : advanceY x t (B j) Y j = t := by
  simp [advanceY,tailCol,h j le_rfl,hb.diag]

theorem advanced_reset {x : R} (hx : x ≠ 0) (z y : Col) :
    advanceY x x z y = x • z := by
  rw [advanceY,tailCol,smul_sub,smul_smul,inv3 _ hx,one_smul]; abel

theorem Direct.size {f : Read} {B : Columns} {i : ℕ} {u U y Y : Col} {l o : List Col}
    {P : Columns → Prop} (d : Direct f B i u U l o y Y P) : o.length = l.length := by
  induction d <;> simp_all only [List.length_append,List.length_singleton]

def allowed (m : Count) (t : R) := if m = 0 then t = 0 else m = 2 ∨ t ≠ 0
instance (m : Count) (t : R) : Decidable (allowed m t) := by unfold allowed; infer_instance

def line (q : Q) (C : Columns) (j : ℕ) (Y : Col) :=
  match q with
  | none => (0:R)
  | some p => p.r * form C p.loc j Y

/-- D is the value of the pending linear test on the current
normalized direct column. It is stored for each permitted mark sum. -/
structure Data where
  q : Q
  m : Count
  h : R
  D : R → R
  L : Read

def Data.state (d : Data) (j : ℕ) : State :=
  ⟨d.m,d.q.isSome,near j d.q,d.D 0⟩

def Stripped (q : Q) := ∀ p, q = some p → p.old = []

structure Good (d : Data) (j : ℕ) : Prop where
  valid : Valid d.q j
  simple : Stripped d.q
  affine : d.m = 1 → d.q ≠ none → ∀ t, t ≠ 0 → d.D t = d.D 0 + t
  ok : (d.state j).ok

/-- Representation of a partial solution for a given pair of linear
forms. If cold, the initial normalized vector may still be unknown. -/
def DoneAt (f g : Read) (B : Columns) (i : ℕ) (u U : Col) (l : List Col) (n : ℕ)
    (price : ℚ) (d : Data) (cold sealed : Bool) :=
  ∀ a, allowed d.m a →
    ∃ o y Y P, Direct f B i u U l o y Y P ∧ Above Y (i+l.length) ∧
      (cold = false → g y = d.h+a) ∧
      (d.q ≠ none → d.L Y = d.D a) ∧
      ∀ C, P C →
        (∀ W, line d.q C (i+l.length) W = d.L W) ∧
        Prefix g C i o n price d.q ∧
        (sealed = true → Closed g C i o n price)

def origin : Data := ⟨none,0,0,fun _ => 0,0⟩

theorem start_good (i : ℕ) : Good origin i := by
  constructor <;> simp [origin,Valid,Stripped,Data.state,State.ok,near]

theorem start (f g : Read) (B : Columns) (i : ℕ) (u U : Col) (h : Above U i) :
    DoneAt f g B i u U [] 0 0 origin true true := by
  intro a _
  exact ⟨[],u,U,_,.start,h,by simp,by simp [origin],
    fun C _ => ⟨fun _ => rfl,init _ _ _,fun _ s hs => ⟨_,hs,Conflict.empty _ _ _ _⟩⟩⟩

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
