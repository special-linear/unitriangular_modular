module

public import FixedModulusAsymptotics.Upper.Windows.Offer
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

open Paths
/-- If the row being eliminated agrees with the row at the reserved
boundary position on the tail, multiplication by the inverse leaves
only a single extra entry at that boundary. -/
private theorem match_row {g V : Unitriangular d m} {i j : Fin (d+1)}
    (hi : matrix V i = M i)
    (he : matrix g i = M i + matrix V j) :
    matrix (g*V⁻¹) i = M i + M j := by
  funext k
  rw [← hi] at he
  change (matrix g * matrix V⁻¹) i k = M i k + M j k
  have hh (r : I) : (matrix V * matrix V⁻¹) r k = M r k := by
    change matrix (V * V⁻¹) r k = _
    rw [mul_inv_cancel]; rfl
  rw [← hh,← hh,Matrix.mul_apply,he,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]


theorem rowList_eq (r : Fin d) (j : I) (t : ℕ) (ht : t ≤ 1) (hj : r.succ < j) (f : I → R) :
    rowList r.succ j f t = List.ofFn fun a : Fin (j.val-t-r.val-1) =>
      f ⟨r.val+2+a.val,by omega⟩ := by
  simp [Fin.lt_def] at hj
  unfold rowList
  split
  · rename_i h
    apply List.ext_getElem
    · simp [h]; omega
    intro l hl hl'
    rw [List.getElem_append]
    split
    · simp [win]
    rename_i hh
    simp [win] at hh hl hl' ⊢
    congr 1
    apply Fin.ext
    simp; omega
  have he : t = 1 := by omega
  apply List.ext_getElem
  · simp [he]; omega
  intro l hl hl'
  simp [win]

variable [NeZero m]

theorem clear (g : G) (r : Fin d) (i j : I) (k t b n : ℕ) (hir : i < r.castSucc)
    (hk' : r.val ≤ i.val+k) (hj : r.succ < j) (ht : t ≤ 1)
    (hg : Tail (j.val-t) g)
    (hw : Chain m 1 [b] (rowList r.succ j (matrix g i) t) n) :
    ∃ g' : G, Tail (j.val-t) g' ∧ matrix g' i = M i ∧
      (∀ a, a < r.castSucc → a ≠ i → matrix g a = M a → matrix g' a = M a) ∧
      ∀ l, Cost g' l → Cost g (l+n+(2*m+2*(k*budget m k))) := by
  let q := j
  have hr : r.val < j.val-t := by simp [Fin.lt_def] at hj; omega
  have hq : j.val-t ≤ d := by omega
  rw [rowList_eq r j t ht hj] at hw
  obtain ⟨P,_,_,hP,_⟩ := adjust 1 r.castSucc (matrix g i) (Ioi r.castSucc) d d
    (by intro a ha; exact ⟨mem_Ioi.mp ha,by omega,by omega⟩)
  rw [one_mul] at hP
  have hh : (List.ofFn fun a : Fin (j.val-t-r.val-1) =>
      matrix g i ⟨r.val+2+a.val,by omega⟩) = List.ofFn fun a : Fin (j.val-t-r.val-1) =>
      matrix P r.castSucc ⟨r.val+2+a.val,by omega⟩ := by
    congr 1
    funext a
    rw [hP,ite_eq_left (by simp [Fin.lt_def]; omega)]
  rw [hh] at hw
  obtain ⟨V,hv,hf,hvt,hrow⟩ := Chain.interval r P hr hq isUnit_one hw
  let set := Ioc i r.castSucc
  have hset : ∀ a ∈ set, i < a ∧ a.val ≤ i.val+k ∧ a.val ≤ j.val-t := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_Ioc.mp ha
    exact ⟨ha,by simpa using (Fin.le_def.mp ha').trans hk', by simp [Fin.le_def] at ha'; omega⟩
  have hsize : set.card ≤ k := by
    have := Finset.card_le_card_of_injOn (fun j : I => j.val-i.val-1)
      (s := set) (t := range k)
      (by intro j hj; obtain ⟨hl,hu⟩ := hset j hj; exact mem_range.mpr (by dsimp; omega))
      (by intro j hj l hl he; have := (hset j hj).1; have := (hset l hl).1
          dsimp at he; omega)
    simpa using this
  obtain ⟨B,hb,hbt,hB,hB'⟩ := adjust g i (M i + matrix V r.castSucc) set k (j.val-t) hset
  have he : matrix (g*B) i = M i + matrix V r.castSucc := by
    funext j
    rw [hB]
    split
    · rfl
    rename_i hj
    simp only [set,mem_Ioc,not_and] at hj
    rcases lt_trichotomy j i with hl|rfl|hl
    · simp [matrix_of_lt _ hl,Matrix.one_apply_ne hl.ne.symm,matrix_of_lt V (hl.trans hir)]
    · simp [matrix_diagonal,matrix_of_lt V hir]
    have hj' := lt_of_not_ge (hj hl)
    rw [Pi.add_apply,Matrix.one_apply_ne hl.ne,zero_add]
    by_cases hq' : j.val ≤ q.val-t
    · rw [hrow j hq',hP,ite_eq_left (mem_Ioi.mpr hj')]
    have he1 : matrix g i j = M i j := congrFun (hg j (by omega)) i
    have he2 : matrix V r.castSucc j = M r.castSucc j := congrFun (hvt j (by omega)) _
    rw [he1,he2,Matrix.one_apply_ne hl.ne,Matrix.one_apply_ne hj'.ne]
  let H := g*B*V⁻¹
  have hh' : matrix H i = M i + M r.castSucc :=
    match_row (hf _ hir) he
  obtain ⟨D,hc,hct,hC,hC'⟩ := adjust H i (M i) set k (j.val-t) hset
  refine ⟨H*D,((hg.mul hbt).mul hvt.inv).mul hct,?_,?_,?_⟩
  · funext j
    rw [hC]
    split
    · rfl
    rename_i hj
    have hne : r.castSucc ≠ j := by rintro rfl; exact hj (mem_Ioc.mpr ⟨hir,le_rfl⟩)
    rw [hh',Pi.add_apply,Matrix.one_apply_ne hne,add_zero]
  · intro j hj hji he
    apply hC' _ hji
    have ha' := hB' _ hji he
    exact row_cancel _ (ha'.trans (hf _ hj).symm)
  intro l hl

  have h := (((hl.mul hc.inv).mul hv).mul hb.inv)
  simp only [H,mul_inv_cancel_right,inv_mul_cancel_right] at h
  apply h.weaken
  have := Nat.mul_le_mul_right (budget m k) hsize
  omega

end Sweep

end UnitriangularModularDiameter.FixedModulus
