module

public import FixedModulusAsymptotics.Upper.Sweeps.Transit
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


namespace Track

variable {d m : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)
variable [Fact (Nat.Prime m)]

theorem pivot (g : G) (s : Finset I) (w : Vec m I) (p j : I)
    (hw : ∃ x ∈ seg p j (vec g s), dot w x ≠ 0) :
    ∃ i ∈ s, w i ≠ 0 ∧ ∀ l ∈ s, l < i → w l = 0 := by
  let t := s.filter (fun a => w a ≠ 0)
  have ht : t.Nonempty := by
    obtain ⟨x,hx,h⟩ := hw
    unfold seg at hx
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hx
    by_contra he
    apply h
    apply sum_eq_zero
    intro a _
    by_cases ha : a ∈ s
    · have h0 : w a = 0 := by
        by_contra h'
        exact he ⟨a,mem_filter.mpr ⟨ha,h'⟩⟩
      rw [h0,zero_mul]
    simp [vec,ha]
  obtain ⟨hi,hwi⟩ := mem_filter.mp (min'_mem t ht)
  refine ⟨_,hi,hwi,fun l hl hlt => ?_⟩
  by_contra h
  exact hlt.not_ge (min'_le t l (mem_filter.mpr ⟨hl,h⟩))

theorem project (g : G) (s : Finset I) (w : Vec m I) (i p : I) (k : ℕ)
    (hi : i ∈ s) (hw : w i ≠ 0) (h0 : ∀ l ∈ s, l < i → w l = 0)
    (hk : s.card ≤ k) (hs : ∀ a ∈ s, a < p ∧ p.val ≤ a.val+k) :
    ∃ A : G, Cost A (k*budget m k) ∧ Tail p.val A ∧
      (∀ j, w i * matrix (A*g) i j = dot w (vec g s j)) ∧
      ∀ a, a ≠ i → matrix (A*g) a = matrix g a := by
  obtain ⟨A,hc,ht,hA,hA'⟩ := combine g i (fun a => w a / w i) (s.filter (i < ·)) k p.val
    (fun a ha => by
      obtain ⟨ha,hi'⟩ := mem_filter.mp ha
      have := hs a ha
      have := hs i hi
      exact ⟨hi',by omega,by omega⟩)
  refine ⟨A,hc.weaken (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hk)),ht,?_,hA'⟩
  intro j
  rw [hA,mul_add,mul_sum]
  have he : dot w (vec g s j) = ∑ a ∈ s, w a * matrix g a j := by
    simp [dot,vec,mul_ite]
  rw [he,← add_sum_erase _ _ hi,sum_filter]
  congr 1
  rw [← add_sum_erase s (fun a => if i < a then w i * (w a / w i * matrix g a j) else 0) hi,
    ite_eq_right (lt_irrefl _),zero_add]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  rcases lt_or_gt_of_ne hne with h|h
  · rw [ite_eq_right h.not_gt,h0 _ ha h,zero_mul]
  rw [ite_eq_left h,← mul_assoc,mul_div_cancel₀ _ hw]

theorem limit_card (i p : I) (k : ℕ) (h : p.val ≤ i.val+k) : (Ioc i p).card ≤ k := by
  have hh := Finset.card_le_card_of_injOn (fun j : I => j.val-i.val-1)
    (s := Ioc i p) (t := range k)
    (by intro a ha; obtain ⟨_,_⟩ := mem_Ioc.mp ha; exact mem_range.mpr (by dsimp; omega))
    (by intro a ha b hb he; have := (mem_Ioc.mp ha).1; have := (mem_Ioc.mp hb).1
        dsimp at he; omega)
  simpa using hh


theorem direct_pass (g : G) (r : Fin d) (j : I) (s : Finset I) (k : ℕ)
    (hj : r.succ < j) (ht : Tail j.val g)
    (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+k)
    (hk : s.card ≤ k) (w : Vec m I) (i : I) (hi : i ∈ s) (hwi : w i ≠ 0)
    (h0 : ∀ l ∈ s, l < i → w l = 0)
    (P : ℕ → ℕ → Prop) (h : ∀ z, ∃ n t, Pass (dot w) 1 z (seg r.succ j (vec g s)) n t ∧ P n t) :
    ∃ (H : G) (n t : ℕ), Tail j.val H ∧ matrix H i = M i ∧
      (∀ a, a < r.castSucc → a ≠ i → matrix g a = M a → matrix H a = M a) ∧
      size H (s.erase i) r.succ j ≤ t ∧ P n t ∧
      ∀ l, Cost H l → Cost g (l+(n+3*(k*budget m k))) := by
  let p := r.succ
  have hs : ∀ a ∈ s, a < p ∧ p.val ≤ a.val+k := by
    intro a ha
    obtain ⟨hh,hk'⟩ := hsub a ha
    simp [Fin.lt_def] at hh
    simp [Fin.lt_def,p]; omega
  obtain ⟨A,hc,htA,hA,hA'⟩ := project g s w i p k hi hwi h0 hk hs
  obtain ⟨hip,hk'⟩ := hs i hi
  have hset : ∀ a ∈ Ioc i p, i < a ∧ a.val ≤ i.val+k ∧ a.val ≤ p.val :=
    fun a ha => by obtain ⟨ha,hp⟩ := mem_Ioc.mp ha; exact ⟨ha,by omega,hp⟩
  have hp : p < j := hj
  obtain ⟨B,hb,htB,hB,hB'⟩ := adjust (A*g) i (fun _ => (w i)⁻¹) (Ioc i p) k p.val hset
  let G₀ := A*g*B
  have hG : Tail j.val G₀ := ((htA.mono hp.le).mul ht).mul (htB.mono hp.le)
  have hz : w i * matrix G₀ i p = 1 := by
    unfold G₀
    rw [hB,ite_eq_left (mem_Ioc.mpr ⟨hip,le_rfl⟩),mul_inv_cancel₀ hwi]
  have hc' (l) (hl : p < l) : C G₀ l = C (A*g) l := cancel B l (htB _ hl) _
  obtain ⟨n,t,hpass,hn⟩ := h (C G₀ p)
  obtain ⟨H,htH,_,hHi,hT,hF,hr⟩ := act (dot w) _ hwi (s.erase i) i j (vec g s)
    hpass p hp.le rfl one_ne_zero G₀ hG hz (fun _ _ => by simp [C])
    (fun l hl _ => by
      rw [show matrix G₀ i l = matrix (A*g) i l from congrFun (hc' l hl) i,hA])
    (fun l hl _ a ha => by
      obtain ⟨hai,ha⟩ := mem_erase.mp ha
      rw [show matrix G₀ a l = matrix (A*g) a l from congrFun (hc' l hl) a,hA' a hai]
      simp [vec,ha])
  obtain ⟨D,hD,htD,hd',hd''⟩ := adjust H i (M i) (Ioc i p) k p.val hset
  have hsize : size (H*D) (s.erase i) p j = size H (s.erase i) p j := by
    unfold size
    congr 1
    apply seg_eq
    intro l hl _
    funext a
    have hh : matrix (H*D) a l = matrix H a l := congrFun (cancel _ _ (htD l hl) H) a
    simp [vec,hh]
  refine ⟨H*D,n,t,htH.mul (htD.mono hp.le),?_,?_,hsize.le.trans hT,hn,?_⟩
  · funext l
    rw [hd']
    split
    · rfl
    rename_i hl
    by_cases hil : i < l
    · have hpl : p < l := lt_of_not_ge (fun h => hl (mem_Ioc.mpr ⟨hil,h⟩))
      by_cases hlj : l ≤ j
      · rw [hHi l hpl hlj,Matrix.one_apply_ne hil.ne]
      exact congrFun (htH l (lt_of_not_ge hlj)) i
    rcases eq_or_lt_of_le (le_of_not_gt hil) with rfl|hl
    · rw [matrix_diagonal,Matrix.one_apply_eq]
    rw [matrix_of_lt _ hl,Matrix.one_apply_ne hl.ne.symm]
  · intro a ha hai ha'
    apply hd'' a hai
    apply hF a (ha.trans (by simp [p,Fin.lt_def]))
    exact hB' _ hai ((hA' _ hai).trans ha')
  intro l hl
  have hc0 := hl.mul hD.inv
  rw [mul_inv_cancel_right] at hc0
  have hc1 := hc.inv.mul ((hr _ hc0).mul hb.inv)
  simp only [G₀,mul_inv_cancel_right,inv_mul_cancel_left] at hc1
  apply hc1.weaken
  have := Nat.mul_le_mul_right (budget m k) (limit_card _ _ k hk')
  omega

end Track

end Sweep

end UnitriangularModularDiameter.FixedModulus
