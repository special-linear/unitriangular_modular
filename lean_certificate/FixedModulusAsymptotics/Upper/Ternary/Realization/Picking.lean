module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Sample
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


def rho : ℚ := 81409/50631

theorem Pool.book (h : Pool L N l b t) : Book L N l (value L b t) := by
  induction h with
  | nil => simpa [value] using Book.nil (L := L)
  | push he hp h ih =>
    convert Book.push he hp.paint ih using 1
    unfold value; push_cast; ring

def cutoff (L : ℕ) (q : ℕ) := 4*(fund L + 40)*L ≤ q

def bound (L S r : ℕ) (u : ℚ) : ℚ := u + rho*r*S + 11*S/L + 10

theorem pick [FiniteDimensional R W] [Fintype (Forms W)] (h : W ≤ frame a k)
    (hL : 0 < L) (hq : cutoff L q) (hW : q ≤ finrank R W) (hS : 0 < S)
    (p : Draws W → ℚ) (hp : Pending.avg p ≤ u + 10*N) (hv : ∀ x, -(S:ℚ) ≤ p x)
    (hN : N*L ≤ S+L) (hu : u ≤ fund L*S+6*S) :
    ∃ x, GoodRow W (first h x) ∧ GoodRow (reduce W (first h x)) (second h x) ∧
      p x ≤ u + 11*S/L + 10 := by
  have hpL : 0 < (L:ℚ) := by exact_mod_cast hL
  have h₁ : 1 ≤ (L:ℚ) := by exact_mod_cast hL
  have h₂ : 1 ≤ (S:ℚ) := by exact_mod_cast hS
  have hn : (N:ℚ) ≤ S/L+1 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hpL]
    have : (N:ℚ)*L ≤ S+L := by exact_mod_cast hN
    linarith
  have hs : (S:ℚ)/L ≤ S := div_le_self (by positivity) h₁
  have hpos := fund_pos L
  have hm : u+10*N+S/L+S ≤ (fund L+40)*S := by linarith
  have hcard : 4*(fund L+40)*L < (Fintype.card (Forms W):ℚ) :=
    hq.trans_lt (by exact_mod_cast hW.trans_lt (forms_card W))
  obtain ⟨x,hx,he,hpx⟩ := select h p hp hv (by positivity) hm (by
    rw [← mul_div_assoc,lt_div_iff₀ hpL]
    linarith [mul_lt_mul_of_pos_right hcard (show (0:ℚ) < S by positivity)])
  exact ⟨x,hx,he,by rw [mul_div_assoc]; linarith⟩

/-- Combine the two block averages at the current token counts. Selecting
the cheaper guarantee and excluding dependent draws retains the rate
rho, with an explicit finite block error. -/
theorem Pool.pick [FiniteDimensional R W] (h : Pool L N l b t)
    (hw : Held W l) (hf : W ≤ frame a k) (B : Columns) (ht : Chain.Tri B) (i : ℕ)
    (hL : 0 < L) (hq : cutoff L q) (hW : q ≤ finrank R W)
    (hS : 0 < S) (hl : l.length ≤ S) (hN : N*L ≤ S+L) :
    (∃ f u, GoodRow W f ∧ Orders f B L i N l u ∧ 3*S+u ≤ bound L S 2 (value L b t)) ∨
    (∃ f e u, GoodRow W f ∧ GoodRow (reduce W f) e ∧ Requests f e B L i N l u ∧
      5*S+u ≤ bound L S 3 (value L b t)) := by
  let _ : Fintype (Forms W) := formsType W
  obtain ⟨p,d,hp,hd,ha,hb⟩ := h.offers hw (shift_first hf) (shift_second hf) B ht i
  have hval := h.book.cost.2.trans (mul_le_mul_of_nonneg_left
    (show (l.length:ℚ) ≤ S by exact_mod_cast hl) (fund_pos L))
  by_cases hm : 3*(S:ℚ)+437/1125*b+5324/10125*t ≤ rho*2*S
  · have hh : Pending.avg p ≤ (value L b t+rho*2*S-3*S)+10*N := by linarith
    obtain ⟨x,hx,_,hx'⟩ := Realize.pick hf hL hq hW hS p hh
      (fun x => (neg_nonpos.mpr (by positivity)).trans ((hp x).nonneg (lift_good hf x.1)))
      hN (by unfold rho; linarith)
    exact .inl ⟨_,_,hx,hp x,by unfold bound; push_cast; linarith⟩
  have hh : Pending.avg d ≤ (value L b t+rho*3*S-5*S)+10*N := by
    unfold rho at *; linarith
  obtain ⟨x,hx,he,hx'⟩ := Realize.pick hf hL hq hW hS d hh
    (fun x => (neg_le_neg (by exact_mod_cast hl : (l.length:ℚ) ≤ S)).trans
      ((hd x).floor (lift_good hf x.2))) hN (by unfold rho; linarith)
  exact .inr ⟨_,_,_,hx,he,hd x,by unfold bound; push_cast; linarith⟩

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
