module

public import FixedModulusAsymptotics.ThreePlan
import FixedModulusAsymptotics.PathBound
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


namespace Three

open Track

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

open Signal

theorem move : rate.Valid := by
  intro d g r j s k hj hg ht hs hsub hk
  let l := sites r.succ j
  have hw : l.length ≤ j.val-r.val := by simp [l,sites]; omega
  have hsize : support (cols g s l) = size g s r.succ j := by unfold l; rw [at_sites]; rfl
  obtain ⟨w,hw,hh⟩ := plan g s l hs (j.val-r.val) hw
  obtain ⟨i,hi,hwi,h0⟩ : ∃ i ∈ s, w i ≠ 0 ∧ ∀ l ∈ s, l < i → w l = 0 := by
    let u := s.filter (fun a => w a ≠ 0)
    have hu : u.Nonempty := by simpa [u,Finset.Nonempty] using hw
    obtain ⟨hi,hwi⟩ := mem_filter.mp (min'_mem u hu)
    refine ⟨_,hi,hwi,fun l hl hlt => ?_⟩
    by_contra h
    exact hlt.not_ge (min'_le u l (mem_filter.mpr ⟨hl,h⟩))

  have he := card_erase_of_mem hi
  unfold Track.Rate.Move
  simp only [rate]
  rcases hh with h|h
  · rw [show cols g s l = seg r.succ j (vec g s) from at_sites _ _ _ _] at h
    obtain ⟨H,n,t,htH,hHi,hF,hT,hn,hc⟩ := direct_pass g r j s k hj ht hsub hk w i hi hwi h0
      (fun n t => 880*n + pot t (j.val-r.val) (s.card-1) ≤
        1455*(j.val-r.val) + pot (size g s r.succ j) (j.val-r.val) s.card + 2000) h
    refine ⟨i,hi,H,n+3*(k*budget 3 k),j,by omega,le_rfl,htH,hHi,hF,?_,hc⟩
    simp only [Nat.sub_self,Nat.add_zero,Nat.mul_one,he]
    unfold overhead pot
    unfold pot at hn
    omega
  have hsp : ∀ a ∈ s, a < r.succ ∧ r.succ.val ≤ a.val+k := by
    intro a ha
    obtain ⟨hh,hk'⟩ := hsub a ha
    simp [Fin.lt_def] at hh
    simp [Fin.lt_def]; omega
  obtain ⟨A,hc,htA,hA,hA'⟩ := project g s w i r.succ k hi hwi h0 hk hsp
  have hd : Head (A*g) r.succ k := by
    intro a ha
    have := (hsub i hi).2
    have hne : a ≠ i := by simp at ha; omega
    rw [hA' _ hne,hg _ ha]
  have hj' := (hsp i hi).1
  obtain ⟨B,hB,hb⟩ := scan g (A*g) s w r.succ i j k hj'.le hj hwi hd hA' hA _
    (clean_last _ _ _ hj) 1 (by decide)
  obtain ⟨H,z,t,b,htH,hF,hW,hn,hr⟩ := hB.finish hj'.le hj ((htA.mono hj.le).mul ht) (by decide)
  obtain ⟨H',ht',hi',hf',hr'⟩ := clear H r i j k 1 b t (hsub _ hi).1 (by have := (hsub i hi).2; omega)
    hj le_rfl htH hW
  let j' : Fin (d+1) := ⟨j.val-1,by omega⟩
  have hj'' : j'.val = j.val-1 := rfl
  refine ⟨i,hi,H',t+(2*3+2*(k*budget 3 k))+z+(k*budget 3 k),j',hj''.ge,by omega,ht',hi',?_,?_,?_⟩
  · intro a ha hai ha'
    exact hf' a ha hai (hF a (ha.trans (by simp [Fin.lt_def])).le ((hA' _ hai).trans ha'))
  · have hl : l = win r.succ j id ++ [j] := seg_end _ _ hj id
    have hg' : (signals g s l).gains w ≤ (signals g s (win r.succ j id)).gains w + 1 := by
      rw [hl,snoc]
      simp only [Signal.add,good]; split <;> omega
    have hv : visible g s (win r.succ j id) w ≤ visible g s l w := by
      rw [hl]; simp [visible,cols]
    have hlen : (win r.succ j id).length ≤ l.length := by rw [hl]; simp
    rw [show j.val-j'.val = 1 by omega,he]
    have hp : 880*(j'.val-r.val)*min (s.card-1) 20 ≤ 880*(j.val-r.val)*min s.card 20 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold pot overhead
    omega
  intro n hn'
  have hc' := hc.inv.mul (hr _ (hr' n hn'))
  rw [inv_mul_cancel_left] at hc'
  apply hc'.weaken
  omega

theorem upper : upperCoefficient 3 ≤ 291/352 := by
  refine (rate.upper move).trans_eq ?_
  change (1455 : ℝ) / (2 * (880 : ℕ)) = _
  norm_num

end Three

end Sweep

end UnitriangularModularDiameter.FixedModulus
