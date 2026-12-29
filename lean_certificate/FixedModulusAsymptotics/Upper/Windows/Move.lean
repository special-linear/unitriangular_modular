module

public import FixedModulusAsymptotics.Upper.Windows.Clear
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

def blockCost (k : ℕ) :=
  1000*(k*budget m k+10)+c.scale*(2*m+3*(k*budget m k))

theorem move (ok : Offer c) (g : G) (r : Fin d) (j : I) (k : ℕ) (s : Finset I)
    (hj : r.succ < j) (hg : Head g r.succ k) (ht : Tail j.val g)
    (hs : s.Nonempty) (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+k)
    (hk : s.card ≤ k) :
    ∃ i ∈ s, ∃ (g' : G) (n t : ℕ), t ≤ 1 ∧ Tail (j.val-t) g' ∧
      matrix g' i = M i ∧
      (∀ a, a < r.castSucc → a ≠ i → matrix g a = M a → matrix g' a = M a) ∧
      2*c.scale*n*s.card ≤ (c.target*s.card + err (m := m))*(j.val-r.val)*(1+t)
        + 2*c.blockCost k*s.card ∧
      ∀ l, Cost g' l → Cost g (l+n) := by
  let xs := win r.succ j (fun b i => matrix g i b)
  obtain ⟨i,hi,w,hm⟩ := c.choose s hs xs
  obtain ⟨hir,hk'⟩ := hsub i hi
  have hr : r.val < j.val := by simp [Fin.lt_def] at hj; omega
  have hip : i ≤ r.succ := by simp [Fin.lt_def] at hir; simp [Fin.le_def]; omega
  obtain ⟨A,ha,hat,hA,hA'⟩ := combine g i w (s.filter (i < ·)) k j.val (by
    intro b hb
    obtain ⟨hb,hib⟩ := mem_filter.mp hb
    have := (hsub _ hb).1
    simp [Fin.lt_def] at this
    exact ⟨hib,by omega,by omega⟩)
  have he : xs.map (mix s i w) = win r.succ j (matrix (A*g) i) := by
    unfold xs win
    rw [List.map_ofFn]
    congr 1
    funext l
    exact (hA _).symm
  have hd : Head (A*g) r.succ k := by
    intro b hb
    have h : b ≠ i := by simp at hb; omega
    rw [hA' _ h,hg _ hb]
  obtain ⟨H,t,z,l,b,h1,ht',hf,hc,hn,ho⟩ := ok _ _ i _ _ hd hip hj (hat.mul ht)
  obtain ⟨g',ht'',hi',hf',hcost⟩ := clear H r i j k t b l hir (by omega) hj h1 ht' hc
  let n := l+(2*m+2*(k*budget m k))+z+(k*budget m k)
  refine ⟨i,hi,g',n,t,h1,ht'',hi',?_,?_,?_⟩
  · intro a ha' hai he'
    apply hf' a ha' hai
    exact hf _ (by simp [Fin.lt_def] at ha'; simp [Fin.le_def]; omega) ((hA' _ hai).trans he')
  · rw [he] at hm
    have hs' : xs.length ≤ j.val-r.val := by simp [xs]; omega
    have hd' := hm.trans (Nat.mul_le_mul_left _ hs')
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right (1+t) hd') _)
    unfold n blockCost
    linarith [Nat.mul_le_mul_left (2*s.card) hn]
  intro y hy
  have hh := ha.inv.mul (ho _ (hcost y hy))
  rw [inv_mul_cancel_left] at hh
  apply hh.weaken
  unfold n
  have := Nat.mul_le_mul_right (budget m k) ((card_filter_le s (i < ·)).trans hk)
  omega

end Window

end Sweep

end UnitriangularModularDiameter.FixedModulus
