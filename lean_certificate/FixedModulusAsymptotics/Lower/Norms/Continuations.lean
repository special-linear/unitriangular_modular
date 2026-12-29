module

public import FixedModulusAsymptotics.Lower.Norms.Simultaneous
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

namespace Traces

namespace Path

open Finset

noncomputable section

set_option maxHeartbeats 600000


variable (p : Data) (d : ℕ)

theorem shift_pos {M : Op} {a : ℝ} (h : Tri M a) (ha : 0 ≤ a) (j : ℕ) :
    Tri (shift j M) a := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.tail ha

theorem shift_comp (M N : Op) (j : ℕ) :
    shift j (M.comp N) = (shift j M).comp (shift j N) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [shift,ih]
    apply LinearMap.ext
    intro f; ext l; cases l <;> rfl

theorem shift_tail (M : Op) (j : ℕ) : shift j (tailOp M) = shift (j+1) M := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg tailOp ih

theorem shift_T (j n : ℕ) (f : V) :
    shift j (T p (n+1)) f = shift j (W p (n+1)) (shift (j+1) (T p n) f) := by
  rw [T,shift_comp,shift_tail,LinearMap.comp_apply]

theorem shift_W (j n : ℕ) (f : V) (l : Row) (hl : j ≤ l.length) :
    shift j (W p (n+1)) f l =
      f l + shift (j+1) (W p n) (shift j (X p) (shift j (W p (n+1)) f)) l := by
  induction j generalizing f l with
  | zero => exact W_eq p n f l
  | succ j ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      simp only [shift_cons]
      exact ih (fun w => f (a::w)) l (Nat.le_of_succ_le_succ hl)

def U : ℕ → V
  | 0 => T p (d+1) 1
  | j+1 => shift (j+1) (T p (d-j)) 1 +
      shift (j+1) (W p (d-j)) (shift j (X p) (U j))

theorem U_pos (j : ℕ) (l : Row) : 0 ≤ U p d j l := by
  induction j generalizing l with
  | zero => exact (T_tri p _).pos 1 (fun _ => zero_le_one) l
  | succ j ih =>
    exact add_nonneg
      ((shift_pos (T_tri p _) (by positivity) _).pos 1 (fun _ => zero_le_one) l)
      ((shift_pos (W_tri p _) (by norm_num) _).pos _
        ((shift_pos (X_tri p) p.hy _).pos _ ih) l)

theorem U_initial : U p d 0 = U p d 1 := by
  ext l
  rw [U,T_eq,W_eq]
  rfl

theorem shift_end (j : ℕ) (f : V) (l : Row) (hl : j ≤ l.length) :
    shift j (T p 0) 1 l + shift j (W p 0) f l = 1 := by
  induction j generalizing l f with
  | zero => exact add_zero _
  | succ j ih =>
    cases l with
    | nil => simp at hl
    | cons a l => exact ih (fun v => f (a::v)) l (Nat.le_of_succ_le_succ hl)

theorem U_end (l : Row) (hl : l.length = d+1) : U p d (d+1) l = 1 := by
  rw [U,Pi.add_apply,Nat.sub_self]
  exact shift_end _ _ _ l hl.ge

theorem U_step (j : ℕ) (hj : j < d) (l : Row) (hl : l.length = d+1) :
    U p d (j+1) l = shift j (X p) (U p d j) l + U p d (j+2) l := by
  let f := shift (j+2) (T p (d-(j+1))) 1 + shift j (X p) (U p d j)
  have he : U p d (j+1) = shift (j+1) (W p (d-(j+1)+1)) f := by
    unfold f
    rw [map_add,← shift_T,show d-(j+1)+1 = d-j by omega]
    rfl
  have hh := shift_W p (j+1) (d-(j+1)) f l (by omega)
  rw [← he] at hh
  rw [hh]
  conv_rhs => rhs; rw [U,Pi.add_apply]
  unfold f
  simp only [Pi.add_apply]
  rw [add_comm _ (shift j _ _ l),add_assoc]

theorem U_sum (l : Row) (hl : l.length = d+1) (k : ℕ) (hk : k ≤ d) :
    U p d (k+1) l = 1 + ∑ i : Fin d, (if k ≤ i.val then
      shift i.val (X p) (U p d i.val) l else 0) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [U_end p d l hl]
    simp [show ∀ i : Fin d, ¬d ≤ i.val from fun i => not_le.mpr i.isLt]
  | of_succ k hk ih =>
    let F (i : Fin d) := shift i.val (X p) (U p d i.val) l
    have hh (i : Fin d) : (if k ≤ i.val then F i else 0) =
        (if k+1 ≤ i.val then F i else 0) + (if i = ⟨k,hk⟩ then F i else 0) := by
      simp only [Fin.ext_iff]
      split_ifs <;> (try simp) <;> omega
    rw [U_step p d k hk l hl,ih]
    change F ⟨k,hk⟩ + (1 + ∑ i, (if k+1 ≤ i.val then F i else 0)) =
      1 + ∑ i, (if k ≤ i.val then F i else 0)
    simp_rw [hh]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
    ring

theorem shift_X (i : Fin d) (σ : Fin (d+1) → ℕ) (f : V) :
    shift i.val (X p) f (List.ofFn σ) =
      if σ i.castSucc < σ i.succ then
        p.z * f (List.ofFn (σ ∘ Equiv.swap i.castSucc i.succ)) else p.y * f (List.ofFn σ) := by
  induction d generalizing f with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      have hh : List.ofFn (σ ∘ Equiv.swap (0 : Fin (d+1)).castSucc (0 : Fin (d+1)).succ) =
          σ (0 : Fin (d+1)).succ :: σ 0 :: List.ofFn (fun j : Fin d => σ j.succ.succ) := by
        rw [List.ofFn_succ,List.ofFn_succ]
        simp only [Function.comp_apply,Fin.castSucc_zero,Equiv.swap_apply_left,Equiv.swap_apply_right]
        congr 2
      rw [hh,List.ofFn_succ,List.ofFn_succ]
      rfl
    | succ i =>
      have he : List.ofFn (σ ∘ Equiv.swap i.succ.castSucc i.succ.succ) =
          σ 0 :: List.ofFn ((fun j => σ j.succ) ∘ Equiv.swap i.castSucc i.succ) := by
        rw [List.ofFn_succ,← Fin.succ_castSucc]
        simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
          (Fin.succ_ne_zero _).symm]
        congr 1
        apply congrArg List.ofFn
        funext j
        simp only [Function.comp_apply,Equiv.swap_apply_def,Fin.succ_inj]; split_ifs <;> rfl
      rw [he,List.ofFn_succ,Fin.val_succ,shift_cons,← Fin.succ_castSucc]
      exact ih i (fun j => σ j.succ) (fun w => f (σ 0::w))


def labels (σ : State (d+1)) := List.ofFn (fun j => (σ j).val)

def A (k : ℕ) (σ : State (d+1)) := U p d (k+1) (labels d σ)

theorem continuation : Continuation d p.z p.y (A p d) := by
  refine ⟨fun _ _ _ _ => U_pos _ _ _ _,?_⟩
  intro k hk σ _
  unfold A
  rw [U_sum p d _ (by simp [labels]) k hk]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i _
  split
  · have he : U p d (i.val-1+1) = U p d i.val := by
      by_cases h : i.val = 0
      · simp [h,U_initial]
      rw [Nat.sub_add_cancel (by omega)]
    rw [he,labels,labels,shift_X]
    simp only [edge,greedy,compareAt,Fin.lt_def]
    split <;> rfl
  rfl

theorem point_le (l : Row) (f : V) : f l ≤ amp l f := by
  have hh : (f l)^2 ≤ amp l f ^ 2 := by
    rw [amp_sq,pow_two]
    exact single_le_sum (f := fun x => f x * f x) (fun x _ => mul_self_nonneg _) (by simp)
  nlinarith [amp_pos l f]

theorem amp_one (l : Row) : amp l 1 ≤ (l.length : ℝ)^l.length := by
  have hh : (orbit l).card ≤ l.length^l.length :=
    (List.toFinset_card_le _).trans ((List.length_permutations _).le.trans (Nat.factorial_le_pow _))
  have he : amp l 1 ^ 2 = ((orbit l).card : ℝ) := by simp [amp_sq,dot]
  have hg : amp l 1 ≤ ((orbit l).card : ℝ) := by
    have hu : (1:ℝ) ≤ ((orbit l).card : ℝ) := by
      exact_mod_cast card_pos.mpr (show (orbit l).Nonempty from ⟨l,by simp⟩)
    nlinarith
  exact hg.trans (by exact_mod_cast hh)

theorem scale_envelope (s : Scale) (h : s.Tests)
    (ht : ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, s.t n ≤ K) : Envelope s.p.z s.p.y := by
  obtain ⟨K,hK⟩ := ht
  obtain ⟨N,hN⟩ := exists_nat_gt (max K s.base)
  obtain ⟨D,hD⟩ := eventually_atTop.1 hK
  refine ⟨3,eventually_atTop.2 ⟨N+D,?_⟩⟩
  intro j hj
  refine ⟨A s.p j,continuation _ _,?_⟩
  let l := labels j id
  have hl : l.length = j+1 := by simp [l,labels]
  have hd : l.Nodup := List.nodup_ofFn.mpr (fun x y he => Fin.ext he)
  unfold A
  rw [← U_initial]
  change T s.p (j+1) 1 l ≤ _
  refine (point_le l _).trans (((s.simultaneous h _).1 l hl hd 1).trans ?_)
  have hg : max K s.base ≤ (↑(j+1:ℕ):ℝ) := hN.le.trans
    (by exact_mod_cast (show N ≤ j+1 by omega))
  have hn : (1:ℝ) ≤ (↑(j+1:ℕ):ℝ) := by simp
  have hb : s.base^(j+1) ≤ (↑(j+1:ℕ):ℝ)^(j+1) :=
    pow_le_pow_left₀ s.hb.le (max_le_iff.mp hg).2 _
  have hx : s.t (j+1) ≤ (↑(j+1:ℕ):ℝ)^(j+1) :=
    ((hD _ (by omega : D ≤ j+1)).trans (max_le_iff.mp hg).1).trans
      (le_self_pow₀ hn (by omega))
  have hu := amp_one l
  rw [hl] at hu
  rw [show 3*(j+1) = ((j+1)+(j+1))+(j+1) by omega,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul hb hx (s.ht _).le (by positivity)) hu
    (amp_pos _ _) (by positivity)

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
