module

public import FixedModulusAsymptotics.Upper.Five.FivePair
public import FixedModulusAsymptotics.Upper.Five.FiveMean
public import FixedModulusAsymptotics.Upper.Sweeps.Rates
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


namespace Five

open Track

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 5
local notation "M" => (1 : SquareMatrix d 5)
def overhead (k : ℕ) := 500+110*(k*budget 5 k)

def Move (g : G) (r : Fin d) (j : I) (s : Finset I) (k : ℕ) :=
  ∃ i ∈ s, ∃ (H : G) (n : ℕ) (l : I), j.val-1 ≤ l.val ∧ l.val ≤ j.val ∧
    Tail l.val H ∧ matrix H i = M i ∧
    (∀ a, a < r.castSucc → a ≠ i → matrix g a = M a → matrix H a = M a) ∧
    36*n + 9*size H (s.erase i) r.succ l ≤
      67*(j.val-r.val)*(1+(j.val-l.val)) + 9*size g s r.succ j + overhead k ∧
    ∀ b, Cost H b → Cost g (b+n)


theorem move (g : G) (r : Fin d) (j : I) (s : Finset I) (k : ℕ)
    (hj : r.succ < j) (hg : Head g r.succ k) (ht : Tail j.val g)
    (hs : s.Nonempty) (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+k)
    (hk : s.card ≤ k) : Move g r j s k := by
  let xs := seg r.succ j (vec g s)
  have he : xs.length = j.val-r.succ.val := length_seg _ _ _
  have hx : support xs = size g s r.succ j := rfl
  have hlen : j.val-r.succ.val ≤ j.val-r.val := by simp; omega
  have hz : ∀ w : Vec 5 I, (∀ a ∈ s, w a = 0) → ∀ x ∈ xs, dot w x = 0 := by
    intro w hw x h
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp h
    apply sum_eq_zero
    intro a _
    by_cases ha : a ∈ s
    · rw [hw _ ha,zero_mul]
    simp [vec,ha]
  obtain ⟨w,hw,hh⟩ := choose xs s hs hz
  obtain ⟨i,hi,hwi,h0⟩ : ∃ i ∈ s, w i ≠ 0 ∧ ∀ l ∈ s, l < i → w l = 0 := by
    let u := s.filter (fun a => w a ≠ 0)
    have hu : u.Nonempty := by simpa [u,Finset.Nonempty] using hw
    obtain ⟨hi,hwi⟩ := mem_filter.mp (min'_mem u hu)
    refine ⟨_,hi,hwi,fun l hl hlt => ?_⟩
    by_contra h
    exact hlt.not_ge (min'_le u l (mem_filter.mpr ⟨hl,h⟩))
  rcases alternatives w xs hh with h|h
  · obtain ⟨H,n,t,htH,hHi,hF,hT,hn,hc⟩ := direct_pass g r j s k hj ht hsub hk w i hi hwi h0
      (fun n t => 36*n+9*t ≤ 67*xs.length+9*support xs+4) h
    refine ⟨i,hi,H,n+3*(k*budget 5 k),j,by omega,le_rfl,htH,hHi,hF,?_,hc⟩
    simp only [Nat.sub_self,Nat.add_zero,Nat.mul_one]
    unfold overhead
    omega
  have hsp : ∀ a ∈ s, a < r.succ ∧ r.succ.val ≤ a.val+k := by
    intro a ha
    obtain ⟨hh,hk'⟩ := hsub a ha
    simp [Fin.lt_def] at hh
    simp [Fin.lt_def]; omega
  obtain ⟨A,hc,htA,hA,hA'⟩ := project g s w i r.succ k hi hwi h0 hk hsp
  have hp : price (xs.map (dot w)) = price (seg r.succ j (matrix (A*g) i)) := by
    rw [← scale (w i) hwi (seg r.succ j (matrix (A*g) i))]
    simp only [xs,seg,List.map_ofFn,Function.comp_def,hA]
  rw [hp] at h
  have hd : Head (A*g) r.succ k := by
    intro a ha
    have := (hsub i hi).2
    have hne : a ≠ i := by simp at ha; omega
    rw [hA' _ hne,hg _ ha]
  obtain ⟨H,z,htH,hHi,hF,hS,hb,hr⟩ := finish (A*g) r.succ i j k hd (hsp i hi).1 hj
    ((htA.mono hj.le).mul ht) (by have := (hsub i hi).2; simp; omega)
  obtain ⟨e,rfl⟩ : ∃ e : Fin d, e.succ = j :=
    ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
  have ht' : e.succ.val = e.castSucc.val + 1 := rfl
  have hT : size H (s.erase i) r.succ e.castSucc ≤ size g s r.succ e.succ + 1 := by
    apply shrink g H s (s.erase i) _ _ hj
    intro l hl hl' hz'
    have h0' : matrix (A*g) i l = 0 := by
      apply mul_left_cancel₀ hwi
      rw [hA,hz',dot_zero,mul_zero]
    funext a
    unfold vec
    split
    · rename_i ha
      obtain ⟨hai,ha⟩ := mem_erase.mp ha
      rw [hS _ hl hl' h0' a (hsp a ha).1.le,hA' _ hai]
      simpa [vec,ha] using congrFun hz' a
    rfl
  refine ⟨i,hi,H,z+k*budget 5 k,e.castSucc,by omega,by omega,by
    rwa [ht',Nat.add_sub_cancel] at htH,hHi,?_,?_,?_⟩
  · intro a ha hai ha'
    exact hF a (ha.trans (by simp [Fin.lt_def])) hai ((hA' _ hai).trans ha')
  · rw [show e.succ.val-e.castSucc.val = 1 by omega]
    unfold overhead
    omega
  intro l hl
  have hc' := hc.inv.mul (hr _ hl)
  rw [inv_mul_cancel_left] at hc'
  apply hc'.weaken
  omega

def rate : Rate 5 := ⟨36,67,9,overhead,by decide,
  fun t _ _ => 9*t,fun _ _ _ h => Nat.mul_le_mul_left _ h⟩

theorem upper : upperCoefficient 5 ≤ 67/72 := by
  have hv : rate.Valid := by
    intro d g r j s k hj hg ht hs hsub hk
    exact move g r j s k hj hg ht hs hsub hk
  refine (rate.upper hv).trans_eq ?_
  change (67 : ℝ) / (2 * (36 : ℕ)) = _
  norm_num

end Five

end Sweep

end UnitriangularModularDiameter.FixedModulus
