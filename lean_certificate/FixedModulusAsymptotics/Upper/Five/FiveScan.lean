module

public import FixedModulusAsymptotics.Upper.Five.FiveStep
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

theorem seg_succ {α : Type} (p : I) (e : Fin d) (f : I → α) :
    win p e.succ f = seg p e.castSucc f := by
  apply List.ext_getElem
  · simp; omega
  intro l _ _
  simp [win,seg]

theorem scan (g : G) (p i q j : I) (k : ℕ) (hg : Head g p k) (hi : i ≤ p)
    (hj : p < j) (hq : j ≤ q) (Y : I → R) (hy : Clean g p Y) (a : R) (ha : a ≠ 0)
    (hh : Y i = 0 → matrix g i j = 0) :
    ∃ V x n W t, Stage g p j Y a V x n ∧ Repair g p i q j V W t ∧
      2*(n+t) + ((win p j x).map image).sum + image (Y j) ≤
        price (seg p j (matrix g i)) +
        due (Y i) a (matrix g i j) (Y j) (rear (win p j (matrix g i))) + 2*(k*budget 5 k)+4 := by
  induction j using Fin.induction generalizing Y a with
  | zero => simp at hj
  | succ e ih =>
    have he : e.succ.val = e.castSucc.val + 1 := rfl
    by_cases h : p < e.castSucc
    · obtain ⟨v,hv,hv',hc⟩ := control (Y i) a (matrix g i e.succ) (Y e.succ)
        (matrix g i e.castSucc) (Y e.castSucc) (rear (win p e.castSucc (matrix g i))) ha hh
      obtain ⟨V,x,n,W,t,hs,hr,hn⟩ := ih h (by omega) _ (clean_inc hy h v) v⁻¹
        (inv_ne_zero hv) hv'
      obtain ⟨B,hB,ho,hx⟩ := grow g V p e Y x a v n h hv hs
      obtain ⟨D,hD⟩ := repair _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi h hq hv hh hs hB ho hr
      refine ⟨_,_,_,_,_,hB,hD,?_⟩
      have hh' := price_end (win p e.succ (matrix g i)) (matrix g i e.succ)
      rw [← seg_end _ _ hj,seg_succ] at hh'
      have hre : rear (seg p e.castSucc (matrix g i)) =
          next (matrix g i e.castSucc) (rear (win p e.castSucc (matrix g i))) := by
        rw [seg_end _ _ h,(append_info _ _).1]
      rw [hre] at hh'
      rw [win_end _ _ h x,List.map_append,List.map_singleton,List.sum_append,
        List.sum_singleton,hx,seg_succ,hre]
      simp only [inc,matrix_diagonal,mul_one] at hn
      omega
    have hj' : e.succ.val = p.val+1 := by omega
    obtain ⟨V,x,hs⟩ := start g p e.succ k hg hj' a Y hy
    refine ⟨_,_,_,1,0,hs,⟨trivialCost,.one,.one,fixedOne _,?_,?_⟩,?_⟩
    · intro l hl hl'; omega
    · intro l hl hl'; omega
    rw [List.length_eq_zero_iff.mp (show (win p e.succ x).length = 0 by rw [win_length]; omega)]
    have cap : ∀ z, image z ≤ 4 := by decide
    simp only [List.map_nil,List.sum_nil]; have := cap (Y e.succ); omega

theorem mixed (l : List R) : ∃ c a : R, a*c=1 ∧
    2*((l.map fun x => charge 1 (c*x)).sum) ≤ (l.map image).sum := by
  let f (c : R) (t : List R) := (t.map fun x => charge 1 (c*x)).sum
  have he : f 1 l + f 3 l = (l.map image).sum := by
    induction l with
    | nil => simp [f]
    | cons x l ih =>
      simp only [f,List.map_cons,List.sum_cons,image,one_mul] at ih ⊢
      omega
  by_cases h : f 1 l ≤ f 3 l
  · exact ⟨1,1,by decide,show 2*f 1 l ≤ _ by omega⟩
  exact ⟨3,2,by decide,show 2*f 3 l ≤ _ by omega⟩

end Five

end Sweep

end UnitriangularModularDiameter.FixedModulus
