module

public import FixedModulusAsymptotics.Upper.Seven.SevenPivot
public import FixedModulusAsymptotics.Upper.Windows.Finish
import FixedModulusAsymptotics.Upper.Schedules.PathBound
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

theorem visible (g : G) (s : Finset I) (p j i : I) (h : p < j) (hi : i ∈ s) :
    ((win p j (matrix g i)).map Sparse.nz).sum ≤ size g s p j := by
  have aux (l : List (Track.Vec 7 I)) : (l.map (fun x => Sparse.nz (x i))).sum ≤ support l := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      have hh : Sparse.nz (x i) ≤ live x := by
        by_cases hx : x = 0
        · simp [hx,live,Sparse.nz]
        simp [hx,live,Sparse.nz]; split <;> omega
      exact Nat.add_le_add hh ih
  have he : (win p j (vec g s)).map (fun x => Sparse.nz (x i)) =
      (win p j (matrix g i)).map Sparse.nz := by simp [win,List.map_ofFn,Function.comp_def,vec,hi]
  unfold size
  rw [seg_end _ _ h,← he]
  exact (aux _).trans (by simp [support])

/-- The direct branch carries the support term through the next pivot.
At a sparse pair, even replacing the remaining support by the entire
interval fits the same budget. -/
theorem move (g : G) (r : Fin d) (j : I) (s : Finset I) (k : ℕ)
    (hj : r.succ < j) (hg : Head g r.succ k) (ht : Tail j.val g)
    (hs : s.Nonempty) (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+k)
    (hk : s.card ≤ k) : Move g r j s k := by
  by_cases hd : 1 < size g s r.succ j ∧ 13*(j.val-r.succ.val) ≤ 200*size g s r.succ j
  · exact direct _ _ _ _ _ hj ht hsub hk hd.1 hd.2
  obtain ⟨i,hi⟩ := hs
  obtain ⟨hir,hk'⟩ := hsub i hi
  have hip : i ≤ r.succ := by simp [Fin.lt_def] at hir; simp [Fin.le_def]; omega
  obtain ⟨H,z,t,b,htH,hF,hw,hn,hc⟩ := Sparse.paired g r.succ i j k hg hip hj ht
  obtain ⟨A,htA,hA,hA',ha⟩ := clear H r i j k 1 b t hir (by omega) hj le_rfl htH hw
  let l : I := ⟨j.val-1,by omega⟩
  have hl : l.val = j.val-1 := rfl
  refine ⟨i,hi,A,t+(2*7+2*(k*budget 7 k))+z,l,hl.ge,by omega,htA,hA,?_,?_,?_⟩
  · intro a ha hai hh
    exact hA' a ha hai (hF a (by simp [Fin.lt_def] at ha; simp [Fin.le_def]; omega) hh)
  · have := size_le A (s.erase i) r.succ l
    have := visible g s r.succ j i hj hi
    have he : j.val-l.val = 1 := by omega
    rw [he]
    unfold Sparse.price at hn
    unfold overhead
    simp only [Fin.val_succ] at *
    omega
  intro a hh
  simpa only [add_assoc] using hc _ (ha _ hh)

end Field7

end Sweep

end UnitriangularModularDiameter.FixedModulus
