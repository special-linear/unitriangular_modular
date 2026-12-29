module

public import FixedModulusAsymptotics.Upper.Five.FiveScan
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

theorem finish (g : G) (p i j : I) (k : ℕ) (hg : Head g p k) (hi : i < p) (hj : p < j)
    (ht : Tail j.val g) (hk : p.val+1 ≤ i.val+k) :
    ∃ (H : G) (z : ℕ), Tail (j.val-1) H ∧ matrix H i = M i ∧
      (∀ a < p, a ≠ i → matrix g a = M a → matrix H a = M a) ∧
      (∀ l : I, p.val+1 < l.val → l < j → matrix g i l = 0 →
        ∀ a ≤ p, matrix H a l = matrix g a l) ∧
      2*z ≤ price (seg p j (matrix g i)) + 4*(k*budget 5 k)+24 ∧
      ∀ l, Cost H l → Cost g (l+z) := by
  have hy : Clean g p (C g j) :=
    fun l hl hlg => by simp [C,hlg,Matrix.one_apply_ne (hl.trans_lt hj).ne]
  obtain ⟨V,x,n,W,t,hs,hr,hb⟩ := scan g p i j j k hg hi.le hj le_rfl _ hy 1 (by decide)
    (fun h => h)
  obtain ⟨c,a,ha,hc⟩ := mixed (win p j x)
  obtain ⟨U,hf,ht',hu,hcol⟩ := column_word p j hj (fun l => c*x l)
    (fun l hl => by rw [hs.pre l hl,mul_zero]) 1 a (by decide)
  have he : win p j (fun l => c*x l) = (win p j x).map (fun y => c*y) := by
    simp [win,List.map_ofFn,Function.comp_def]
  rw [he,List.map_map] at hu
  simp only [← mul_assoc,ha] at hcol
  obtain ⟨H,htH,hsame,hfixed,hcost⟩ := hs.close hj ht hf ht' hu hcol
  have heq (b : I) (h : b ≤ p) : matrix (H*W) b = matrix (g*V*W) b := by
    funext l
    change (matrix H * matrix W : SquareMatrix d 5) b l =
      (matrix (g*V) * matrix W : SquareMatrix d 5) b l
    simp only [Matrix.mul_apply,hsame b h]
  let e : I := ⟨min (p.val+1) (j.val-1),by omega⟩
  have he' : e.val = min (p.val+1) (j.val-1) := rfl
  have he'' : e.val ≤ i.val+k := by omega
  have htB := htH.mul hr.top
  obtain ⟨B,hB,htB',hbi,hbf⟩ := adjust (H*W) i (M i) (Ioc i e) k e.val
    (fun l hl => by obtain ⟨h,h'⟩ := mem_Ioc.mp hl; exact ⟨h,by omega,h'⟩)
  let N := n + (((win p j x).map fun y => charge 1 (c*y)).sum + 10) + t + (k*budget 5 k)
  refine ⟨H*W*B,N,htB.mul (htB'.mono (by omega)),?_,?_,?_,?_,?_⟩
  · funext l
    rw [hbi]
    split
    · rfl
    rename_i h
    rcases lt_trichotomy l i with hl|rfl|hl
    · rw [matrix_of_lt _ hl,Matrix.one_apply_ne hl.ne.symm]
    · rw [matrix_diagonal,Matrix.one_apply_eq]
    by_cases hlj : l < j
    · have hle : e < l := lt_of_not_ge (fun hh => h (mem_Ioc.mpr ⟨hl,hh⟩))
      rw [heq i hi.le,hr.row l (by omega) hlj.le hlj,Matrix.one_apply_ne hl.ne]
    exact congrFun (htB l (by omega)) i
  · intro l hl hli hlg
    apply hbf _ hli
    have hh := hfixed _ hl.le hlg
    have h' := row_cancel l (hh.trans (hr.fixed.inv l hl).symm)
    rwa [inv_inv] at h'
  · intro l hl hlj hi' b hb'
    have h1 : matrix (H*W*B) b l = matrix (H*W) b l :=
      congrFun (cancel _ _ (htB' l (by omega)) _) b
    rw [h1,heq b hb',hr.safe l hl hlj.le hlj hi' b hb']
  · have hh : C g j j = 1 := matrix_diagonal g j
    rw [hh,show C g j i = matrix g i j from rfl,begin_due] at hb
    unfold N
    change 2*((win p j x).map fun y => charge 1 (c*y)).sum ≤ ((win p j x).map image).sum at hc
    omega
  intro l hl
  have h := (hl.mul hB.inv).mul hr.cost.inv
  rw [mul_inv_cancel_right,mul_inv_cancel_right] at h
  apply (hcost _ h).weaken
  have := Nat.mul_le_mul_right (budget 5 k) (limit_card _ _ k he'')
  simp only [Function.comp_def]
  unfold N
  generalize ((win p j x).map fun y => charge 1 (c*y)).sum = m
  split <;> omega

theorem shrink (G₀ H : G) (s u : Finset I) (p : I) (e : Fin d) (hp : p < e.succ)
    (h : ∀ l : I, p.val+1 < l.val → l < e.succ → vec G₀ s l = 0 → vec H u l = 0) :
    size H u p e.castSucc ≤ size G₀ s p e.succ + 1 := by
  have hle : p ≤ e.castSucc := by simp only [Fin.lt_def, Fin.val_succ] at hp; simp only [Fin.le_def,Fin.val_castSucc]; omega
  have ht : support (seg p e.castSucc (vec G₀ s)) ≤ size G₀ s p e.succ := by
    unfold size
    rw [seg_end _ _ hp,seg_succ]
    simp [support]
  apply le_trans _ (Nat.add_le_add_right ht 1)
  unfold size
  rcases eq_or_lt_of_le hle with he|hl
  · simp [← he,seg,support]
  obtain ⟨b,rfl⟩ : ∃ b : Fin d, b.castSucc = p := ⟨⟨p.val,by omega⟩,rfl⟩
  have hb : b.succ ≤ e.castSucc := by simp only [Fin.lt_def,Fin.val_castSucc] at hl; simp only [Fin.le_def,Fin.val_castSucc,Fin.val_succ]; omega
  rw [seg_start b _ hb,seg_start b _ hb]
  have aux : support (seg b.succ e.castSucc (vec H u)) ≤ support (seg b.succ e.castSucc (vec G₀ s)) := by
    simp only [support,seg,List.map_ofFn,List.sum_ofFn]
    apply sum_le_sum
    intro l _
    simp only [Function.comp_apply]
    unfold live
    split
    · omega
    rename_i hh
    rw [ite_eq_right (fun hz => hh (h _ (by simp; omega) (by simp [Fin.lt_def]; omega) hz))]
  change live _ + support (seg b.succ e.castSucc (vec H u)) ≤ live _ + support (seg b.succ e.castSucc (vec G₀ s)) + 1
  have hl' : live (vec H u b.succ) ≤ 1 := by unfold live; split <;> omega
  omega

end Five

end Sweep

end UnitriangularModularDiameter.FixedModulus
