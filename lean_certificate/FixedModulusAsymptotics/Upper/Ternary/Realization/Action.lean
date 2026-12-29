module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Picking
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

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}

variable {L N b t : ℕ} {u v w : ℚ}

variable {x y : List Col} {z : Col} {Z : Columns}

open Module

variable {S q : ℕ}

variable {c : Fin (d+1)}


theorem drops [FiniteDimensional R W] (h : GoodRow W f) :
    finrank R (reduce W f)+1 ≤ finrank R W := by
  obtain ⟨x,hx,he⟩ := h
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge inf_le_left (fun hn => one_ne_zero (he.symm.trans (hn hx).2))

def overhead (L k : ℕ) : ℚ := 2*slack L + 2*startCost k + 10

theorem overhead_nonneg (L k : ℕ) : 0 ≤ overhead L k := by
  have := slack_ge L; unfold overhead; positivity

/-- A paired sweep removes one column and lowers the dimension of W by
at least one. Preceding it with a direct sweep raises the guaranteed
dimension drop to two. -/
theorem Pool.action [FiniteDimensional R W] (hj : p < j) (hc : c.val+1 = j.val)
    (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) (hk : p.val ≤ a+k)
    (h : Pool L N (region g p j) b t) (hw : Held W (region g p j)) (hf : W ≤ frame a p.val)
    (hL : 0 < L) (hq : cutoff L q) (hW : q ≤ finrank R W)
    (hl : j.val-p.val ≤ S) (hN : N*L ≤ S+L) :
    ∃ H n A m w r, Fixed a H ∧ Tail c.val H ∧ Reach g H n ∧ A ≤ W ∧
      Held A (region H p c) ∧ Book L m (region H p c) w ∧ m ≤ N ∧
      1 ≤ r ∧ finrank R A + r ≤ finrank R W ∧
      (n:ℚ)+w ≤ value L b t + rho*((r:ℚ)+1)*S + 11*S/L + overhead L k := by
  have hlen : (region g p j).length ≤ S := by simpa [region] using hl
  have hs : ((j.val-p.val:ℕ):ℚ) ≤ S := by exact_mod_cast hl
  rcases h.pick hw hf _ (grid_tri g p) (p.val+1) hL hq hW (by omega) hlen hN with h|h
  · obtain ⟨f,u,hh,ho,hb⟩ := h
    obtain ⟨H,n,w,m,hH,hT,hr,hw',hm,hm',hn⟩ := ho.apply hj hc hg ht ha hk hh hw hf
    refine ⟨H,n,_,_,_,1,hH,hT,hr,inf_le_left,hw',hm,hm',le_rfl,drops hh,?_⟩
    unfold bound at hb; unfold overhead; push_cast at hb ⊢
    linarith [Nat.cast_nonneg (α := ℚ) (startCost k)]
  obtain ⟨f,e,u,hh,he,hd,hb⟩ := h
  obtain ⟨A,z,x,hA,hT,hr,hw',ho,hz⟩ := hd.apply hj hg ht ha hk hh hw hf
  have hsub : reduce W f ≤ W := inf_le_left
  let _ := Submodule.finiteDimensional_of_le hsub
  obtain ⟨H,n,w,m,hH,hT',hr',hw'',hm,hm',hn⟩ := ho.apply hj hc hA hT ha hk he hw' (hsub.trans hf)
  refine ⟨H,_,reduce (reduce W f) e,_,_,2,hH,hT',hr.trans hr',inf_le_left.trans hsub,
    hw'',hm,hm',by decide,by have := drops he; have := drops hh; omega,?_⟩
  have hk' : ((k*budget 3 k:ℕ):ℚ) ≤ startCost k := by
    exact_mod_cast (show k*budget 3 k ≤ startCost k by unfold startCost; omega)
  unfold bound at hb; unfold overhead; rw [Nat.cast_add]; norm_num only [Nat.cast_ofNat] at hb ⊢
  linarith

theorem Book.action [FiniteDimensional R W] (hj : p < j) (hc : c.val+1 = j.val)
    (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) (hk : p.val ≤ a+k)
    (h : Book L N (region g p j) u) (hw : Held W (region g p j)) (hf : W ≤ frame a p.val)
    (hL : 0 < L) (hq : cutoff L q) (hW : q ≤ finrank R W)
    (hl : j.val-p.val ≤ S) (hN : N*L ≤ S+L) :
    ∃ H n A m w r, Fixed a H ∧ Tail c.val H ∧ Reach g H n ∧ A ≤ W ∧
      Held A (region H p c) ∧ Book L m (region H p c) w ∧ m ≤ N ∧
      1 ≤ r ∧ finrank R A + r ≤ finrank R W ∧
      (n:ℚ)+w ≤ u + rho*((r:ℚ)+1)*S + 11*S/L + overhead L k := by
  obtain ⟨G',v,o,b,t,hG,hT,hr,he,hw',hp,hv⟩ := h.clean (y := []) rfl hw hg ht ha
  change region G' p j = o at he
  subst o
  obtain ⟨H,n,A,m,w,r,hH,hT',hr',hA,hw'',hb,hm,hl',hr'',hn⟩ :=
    hp.action hj hc hG hT ha hk hw' hf hL hq hW hl hN
  exact ⟨_,_,_,_,_,_,hH,hT',hr.trans hr',hA,hw'',hb,hm,hl',hr'',by rw [Nat.cast_add]; linarith⟩

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
