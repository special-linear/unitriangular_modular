module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Action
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

variable {c : Fin (d+1)}


def slice (a p : ℕ) : frame a p →ₗ[R] (Fin (p-a) → R) where
  toFun x i := x.val (a+i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_inj : Function.Injective (slice a k) := by
  intro x y he
  apply Subtype.ext
  funext i
  by_cases hi : i < a ∨ k ≤ i
  · rw [x.property _ hi,y.property _ hi]
  have h := congrFun he (⟨i-a,by omega⟩ : Fin (k-a))
  change x.val (a+(i-a)) = y.val (a+(i-a)) at h
  rwa [Nat.add_sub_of_le (by omega)] at h

instance (a k : ℕ) : FiniteDimensional R (frame a k) :=
  FiniteDimensional.of_injective _ slice_inj

theorem frame_le (a k : ℕ) : finrank R (frame a k) ≤ k-a := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := slice a k) slice_inj

theorem easy {y : Col} (h : Held W l) (hy : y ∈ W) (hf : f y = 1) :
    ∃ o v n, Route y l v o n ∧ Held (reduce W f) o ∧ n ≤ 2*l.length := by
  induction l generalizing y with
  | nil => exact ⟨_,_,_,.nil _,by simp [Held],le_rfl⟩
  | cons z l ih =>
    rw [held_cons] at h
    have hz : Chain.tailCol (f z) z y ∈ reduce W f :=
      ⟨W.sub_mem h.1 (W.smul_mem _ hy),by simp [Chain.tailCol,hf]⟩
    have ht : Chain.advanceY (f z) 1 z y ∈ W := W.add_mem hy (W.smul_mem _ hz.1)
    have he : f (Chain.advanceY (f z) 1 z y) = 1 := by simp [Chain.advanceY,Chain.tailCol,hf]
    obtain ⟨o,v,n,hr,ho,hc⟩ := ih h.2 ht he
    exact ⟨_,_,_,.cons (f z) 1 one_ne_zero hr,held_cons.mpr ⟨hz,ho⟩,
      by simp only [List.length_cons,miss]; split <;> omega⟩

theorem drain (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) (hk : p.val ≤ a+k)
    (hj : p ≤ j) (hw : Held W (region g p j)) (hf : W ≤ frame a p.val) (hq : finrank R W ≤ q) :
    ∃ H, Fixed a H ∧ Tail j.val H ∧ Held ⊥ (region H p j) ∧
      Reach g H (q*(k*budget 3 k+2*(j.val-p.val))) := by
  induction q using Nat.strong_induction_on generalizing g W with
  | ind q ih =>
    by_cases hz : W = ⊥
    · subst W
      exact ⟨_,hg,ht,hw,fun _ h => h.weaken (by omega)⟩
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨f,_,he⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Space) →ₗ[R] R) (v := x) (by simpa) 1
    let _ := Submodule.finiteDimensional_of_le hf
    have hd := drops (W := W) (f := f) ⟨x,hx,he⟩
    obtain ⟨o,y,n,hr,ho,hn⟩ := easy hw hx he
    obtain ⟨A,hA,hT,hE,hC⟩ := row hr (head p) hj hg ht ha hk (hf hx)
      (fun z hz => by rw [head,LinearMap.comp_apply,hz,frame_face (hf hx)]) rfl
    change region A p j = o at hE
    subst o
    obtain ⟨H,hH,hT',hw',hC'⟩ := ih (q-1) (by omega) hA hT ho (inf_le_left.trans hf) (by omega)
    rw [show (region g p j).length = j.val-p.val from length_seg ..] at hn
    refine ⟨H,hH,hT',hw',(hC.trans hC').weaken ?_⟩
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (k*budget 3 k+2*(j.val-p.val)) (show 1 ≤ q by omega)
    omega


theorem vanished (ht : Tail j.val g) (h : Held ⊥ (region g p j))
    (i b : I) (hi : i < p) (hb : p < b) : matrix g i b = 0 := by
  by_cases hj : j < b
  · exact (congrFun (ht b hj) i).trans (Matrix.one_apply_ne (hi.trans hb).ne)
  have he : top g p b = 0 := h _ (List.mem_ofFn.mpr
    ⟨⟨b.val-p.val-1,by omega⟩,by
      congr 1; ext; simp; omega⟩)
  have hh := congrFun he i.val
  rw [top,head_app,ite_eq_left hi] at hh
  exact hh

theorem prefix_cost (b : ℕ) (hb : b ≤ k) (hp : b ≤ p.val) (hj : p ≤ j)
    (hg : Fixed (p.val-b) g) (ht : Tail j.val g)
    (hz : ∀ i l : I, i < p → p < l → matrix g i l = 0) :
    ∃ H, Fixed p.val H ∧ Tail j.val H ∧ Reach g H (b*(k*budget 3 k)) := by
  induction b generalizing g with
  | zero => exact ⟨_,hg,ht,by simp [Reach]⟩
  | succ b ih =>
    let i : I := ⟨p.val-(b+1),by omega⟩
    have hi : i.val = p.val-(b+1) := rfl
    obtain ⟨A,hc,hT,hA,hA'⟩ := adjust g i (M i) (Ioc i p) k p.val (by
      intro l hl
      obtain ⟨ha,hb'⟩ := mem_Ioc.mp hl
      exact ⟨ha,by omega,hb'⟩)
    have hF : Fixed (p.val-b) (g*A) := by
      intro l hl
      by_cases h : l = i
      · subst l; funext u; rw [hA]
        split
        · rfl
        rename_i hu
        by_cases hpu : p < u
        · rw [hz i u (by omega) hpu, Matrix.one_apply_ne (show i ≠ u by omega)]
        simp only [mem_Ioc,not_and] at hu
        rcases lt_or_eq_of_le (le_of_not_gt (fun h => hu h (le_of_not_gt hpu))) with h|h
        · rw [matrix_of_lt _ h,Matrix.one_apply_ne h.ne.symm]
        subst u; rw [matrix_diagonal,Matrix.one_apply_eq]
      exact hA' l h (hg l (by omega))
    obtain ⟨H,hH,hT',hr⟩ := ih (by omega) (by omega) hF (ht.mul (hT.mono hj)) (by
      intro a l ha hl
      exact (congrFun (cancel A l (hT l hl) g) a).trans (hz a l ha hl))
    have hreach : Reach g (g*A) (k*budget 3 k) := by
      intro l hl
      have hh := hl.mul hc.inv; rw [mul_inv_cancel_right] at hh
      exact hh.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ (limit_card _ _ k (by omega))) _)
    rw [Nat.succ_mul,add_comm (b*_)]
    exact ⟨_,hH,hT',hreach.trans hr⟩


end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
