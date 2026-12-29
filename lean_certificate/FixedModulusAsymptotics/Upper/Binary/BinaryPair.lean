module

public import FixedModulusAsymptotics.Upper.Binary.BinaryStage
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

namespace Two


open Module

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 2
local notation "M" => (1 : SquareMatrix d 2)


variable {p c j i : Fin (d+1)}

open Track Paths

variable {g : Unitriangular d 2} {r : Fin d} {s : Finset (Fin (d+1))} {k : ℕ}


def overhead (k : ℕ) := 5000 + 1000*(k*budget 2 k)

def rate : Rate 2 := ⟨200,373,1600,overhead,by decide,fun _ N b => 400*N*min b 4,by
  intro T N S _
  have := Nat.mul_le_mul_left (400*N) (min_le_right S 4)
  omega⟩

theorem pair (hj : r.succ < j) (hg : Head g r.succ k) (ht : Tail j.val g)
    (hi : i ∈ s) (hir : i < r.castSucc) (hk : r.val+2 ≤ i.val+k)
    (hp : r.succ ≤ c) (hc : c < j)
    (x : Data (Ioo c j)) (free : Bool) (hf : free → x = 0)
    (hb : 200*(4*(j.val-r.val)+(if free then 0 else 2*(Ioo c j).card)) ≤
      746*(j.val-r.val)+200*gain g r.succ c j i x+2000) :
    rate.Move g r j s k := by
  have hip : i ≤ r.succ := by exact hir.le.trans (by simp [Fin.le_def])
  obtain ⟨V,z,n,h,he,hz,hn⟩ := scan g k hg hip x j hj le_rfl
  rw [last_flux] at h
  obtain ⟨U,l,hu,ht',hcu,hcol,hl⟩ := correct x h hp hc hz free hf
  obtain ⟨H,htH,hs,hs',hh⟩ := h.close hj ht hu ht' hcu hcol
  obtain ⟨m,hw,hm⟩ := write_out g (input g c j x) i r.succ j hj
  rw [← he,← hs _ hip] at hw
  obtain ⟨D,hd,hI,hD,hcost⟩ := clear H r i j k 1 1 m hir (by omega) hj le_rfl htH hw
  let a : I := ⟨j.val-1,by omega⟩
  have ha : a.val = j.val-1 := rfl
  refine ⟨i,hi,D,m+(2*2+2*(k*budget 2 k))+(n+l),a,ha.ge,by omega,hd,hI,?_,?_,?_⟩
  · intro b hbi hne hbg
    exact hD b hbi hne (hs' b (hbi.le.trans (by simp [Fin.le_def])) hbg)
  · have hlen : r.succ.val = r.val+1 := rfl
    have hg' := Nat.mul_le_mul (show 400*(a.val-r.val) ≤ 400*(j.val-r.val) by omega)
      (show min (s.erase i).card 4 ≤ min s.card 4 by rw [card_erase_of_mem hi]; omega)
    simp only [rate,overhead,show j.val-a.val = 1 by omega]
    unfold gain saved at hb
    omega
  intro b hc'
  exact (hh _ (hcost b hc')).weaken (by omega)

/-- Choose a direct deletion or a paired deletion using binary masks. -/
theorem mask_move (hj : r.succ < j) (hg : Head g r.succ k) (ht : Tail j.val g)
    (hi : i ∈ s) (hir : i < r.castSucc) (hk : r.val+2 ≤ i.val+k)
    (hp : r.succ ≤ c) (hc : c < j) (h : Can g r.succ c j i)
    (hr : 1119*(j.val-r.succ.val) ≤ 800*test g r.succ c j + 2400)
    (hw : 200*amount (Ioo r.succ j) (matrix g i) ≤ 27*(j.val-r.val)) :
    rate.Move g r j s k := by
  by_cases hs : 54*(j.val-r.val) ≤ 200*saved g r.succ c j i 0
  · apply pair hj hg ht hi hir hk hp hc 0 true (fun _ => rfl)
    simp only [gain,ite_true]
    omega
  obtain ⟨x,hx⟩ := combineMasks g hp hc h
  apply pair hj hg ht hi hir hk hp hc x false (by simp)
  have he : r.succ.val = r.val+1 := rfl
  simp only [Bool.false_eq_true,ite_false,Fin.card_Ioo,test] at *
  omega

end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
