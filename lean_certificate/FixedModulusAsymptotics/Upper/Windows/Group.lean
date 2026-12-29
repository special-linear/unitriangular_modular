module

public import FixedModulusAsymptotics.Upper.Windows.Move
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

variable {d m : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)
local notation "R" => ZMod m

namespace Window

variable [NeZero m] (c : Window m)

def rate (h : ℕ) := c.target*h + err (m := m)
def denom (h : ℕ) := 2*c.scale*h
def fixedCost (h : ℕ) := 2*c.blockCost (h*h+2)*h
def extra (m h N : ℕ) := 2*h*err (m := m)*N

theorem one_move {h N n t b : ℕ} (ht : t ≤ 1) (hb : 0 < b)
    (hn : 2*c.scale*n*b ≤ (c.target*b + err (m := m))*N*(1+t)
        + 2*c.blockCost (h*h+2)*b) :
    c.denom h*n + extra m h N*min (b-1) h ≤
      c.rate h*N*(1+t) + c.fixedCost h + extra m h N*min b h := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  have he := Nat.mul_le_mul_left h hn
  by_cases hh : h ≤ b
  · rw [min_eq_right hh,min_eq_right (by omega : h ≤ b+1)]
    apply Nat.add_le_add_right
    apply Nat.le_of_mul_le_mul_right _ hb
    unfold denom rate fixedCost
    have := Nat.mul_le_mul_right (N*(1+t)) (Nat.mul_le_mul_left (err (m := m)) (by omega : h ≤ b+1))
    linarith
  rw [min_eq_left (by omega : b ≤ h),min_eq_left (by omega : b+1 ≤ h)]
  apply Nat.le_of_mul_le_mul_right _ hb
  have he' : h*(err (m := m)*N*(1+t)) ≤ extra m h N*(b+1) := by
    unfold extra
    exact (show _ ≤ 2*h*err (m := m)*N by
      linarith [Nat.mul_le_mul_left (h*err (m := m)*N) ht]).trans
        (Nat.le_mul_of_pos_right _ hb)
  unfold denom rate fixedCost
  linarith [Nat.zero_le (err (m := m)*N*(1+t)*(b+1))]

theorem batch (ok : Offer c) (h N : ℕ) (g : G) (r : Fin d) (j : I) (s : Finset I)
    (hj : r.val+2+s.card ≤ j.val) (hN : j.val-r.val ≤ N)
    (hg : Head g r.succ (h*h+2)) (ht : Tail j.val g)
    (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+(h*h+2)) (hk : s.card ≤ h*h)
    (hf : ∀ i, i < r.castSucc → i ∉ s → matrix g i = M i) :
    ∃ (g' : G) (n t : ℕ), t ≤ s.card ∧ Tail (j.val-t) g' ∧ Fixed r.val g' ∧
      c.denom h*n ≤ c.rate h*N*(s.card+t) + c.fixedCost h*s.card + extra m h N*min s.card h ∧
      ∀ l, Cost g' l → Cost g (l+n) := by
  induction s using Finset.strongInductionOn generalizing g j with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨g,0,0,by simp,ht,fun b hb => hf b hb (by simp),by simp,fun _ h => h⟩
    obtain ⟨i,hi,H,n,t,ht',htH,hHi,hH,hn,hc⟩ := c.move ok g r j (h*h+2) s
      (by simp [Fin.lt_def]; omega) hg ht hs hsub (by omega)
    have hpos := card_pos.mpr hs
    have hsize := card_erase_of_mem hi
    let j' : I := ⟨j.val-t,by omega⟩
    have he : j'.val = j.val-t := rfl
    have hsub' (a) (ha : a ∈ s.erase i) := hsub _ (mem_of_mem_erase ha)
    have hf' : ∀ a, a < r.castSucc → a ∉ s.erase i → matrix H a = M a := by
      intro a ha hne
      by_cases h : a = i
      · subst a; exact hHi
      exact hH a ha h (hf a ha (fun h' => hne (mem_erase.mpr ⟨h,h'⟩)))
    have hh : Head H r.succ (h*h+2) := by
      intro a ha
      simp only [Fin.val_succ] at ha
      apply hf' a (by simp [Fin.lt_def]; omega)
      intro he
      have := (hsub' a he).2
      omega
    obtain ⟨H',l,u,hu,hT,hF,hb,hc'⟩ := ih _ (erase_ssubset hi) H j' (by omega)
      (by omega) hh htH hsub' (by omega) hf'
    have h1 := c.one_move (h := h) ht' (card_pos.mpr hs) (hn.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)) _))
    refine ⟨H',l+n,t+u,by omega,by rw [← Nat.sub_sub]; exact hT,hF,?_,
      fun x hx => by simpa only [add_assoc] using hc _ (hc' x hx)⟩
    rw [hsize] at hb
    have hh' : s.card = s.card-1+1 := by omega
    have hn' := congrArg (fun z => c.rate h*N*z) hh'
    have hk' := congrArg (fun z => c.fixedCost h*z) hh'
    linarith

end Window

end Sweep

end UnitriangularModularDiameter.FixedModulus
