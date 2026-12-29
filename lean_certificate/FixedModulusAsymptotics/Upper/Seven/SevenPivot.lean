module

public import FixedModulusAsymptotics.Upper.Sweeps.Act
public import FixedModulusAsymptotics.Upper.Seven.Credit
public import FixedModulusAsymptotics.Upper.Seven.Seven
public import Mathlib.Algebra.Field.ZMod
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


namespace Field7
open Track

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 7
local notation "M" => (1 : SquareMatrix d 7)

def overhead (k : ℕ) := 50000+2000*(k*budget 7 k)

def Move (g : G) (r : Fin d) (j : I) (s : Finset I) (k : ℕ) :=
  ∃ i ∈ s, ∃ (H : G) (n : ℕ) (l : I), j.val-1 ≤ l.val ∧ l.val ≤ j.val ∧
    Tail l.val H ∧ matrix H i = M i ∧
    (∀ a, a < r.castSucc → a ≠ i → matrix g a = M a → matrix H a = M a) ∧
    504*n + 72*size H (s.erase i) r.succ l ≤
      1007*(j.val-r.val)*(1+(j.val-l.val)) + 72*size g s r.succ j + overhead k ∧
    ∀ b, Cost H b → Cost g (b+n)

theorem direct (g : G) (r : Fin d) (j : I) (s : Finset I) (k : ℕ)
    (hj : r.succ < j) (ht : Tail j.val g)
    (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+k)
    (hk : s.card ≤ k) (h1 : 1 < size g s r.succ j)
    (hd : 13*(j.val-r.succ.val) ≤ 200*size g s r.succ j) : Move g r j s k := by
  let p := r.succ
  let xs := seg p j (vec g s)
  have he : xs.length = j.val-r.succ.val := length_seg _ _ _
  obtain ⟨w,hw,h⟩ := dense xs h1 (by rwa [he])
  obtain ⟨i,hi,hwi,h0⟩ := pivot g s w p j hw
  obtain ⟨H,n,t,htH,hHi,hF,hT,hn,hc⟩ := direct_pass g r j s k hj ht hsub hk w i hi hwi h0
    (fun n t => 504*n + 72*t ≤ 1007*xs.length + 72*support xs + 400) h
  refine ⟨i,hi,H,n+3*(k*budget 7 k),j,by omega,le_rfl,htH,hHi,hF,?_,hc⟩
  simp only [Nat.sub_self,Nat.add_zero,Nat.mul_one]
  rw [he] at hn
  have hx : support xs = size g s r.succ j := rfl
  have hlen : j.val-r.succ.val ≤ j.val-r.val := by simp; omega
  unfold overhead
  omega

end Field7

end Sweep

end UnitriangularModularDiameter.FixedModulus
