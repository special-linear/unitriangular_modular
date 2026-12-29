module

public import FixedModulusAsymptotics.Lower.Norms.Independence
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


def Dual (n : ℕ) (M N : Op) := ∀ l : Row, l.length = n → l.Nodup →
  ∀ f g : V, dot l f (M g) = dot l (N f) g

variable {M N : Op} {n : ℕ}

theorem Dual.tail (h : Dual n M N) : Dual (n+1) (tailOp M) (tailOp N) := by
  intro l hl hd f g
  unfold dot
  rw [← sub_eq_zero,← sum_sub_distrib]
  let S := (orbit l).image (List.take 1)
  rw [← sum_fiberwise_of_maps_to (t := S) (g := List.take 1)
    (fun x hx => mem_image_of_mem _ hx)]
  refine sum_eq_zero fun u hu => ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  have he := mem_orbit.mp hv
  have hn := he.length_eq.trans hl
  cases v with
  | nil => simp at hn
  | cons a v =>
    simp only [List.length_cons,Nat.succ.injEq] at hn
    have ht := h v hn (List.nodup_cons.mp (he.nodup_iff.mpr hd)).2 (fun k => f (a::k)) (fun k => g (a::k))
    unfold dot at ht
    rw [← sub_eq_zero,← sum_sub_distrib] at ht
    refine Eq.trans ?_ ht
    apply sum_bij' (fun k _ => k.tail) (fun k _ => a::k)
    · intro k hk
      obtain ⟨h1,h2⟩ := mem_filter.mp hk
      cases k with
      | nil => simp at h2
      | cons b k =>
        simp at h2; subst b
        exact mem_orbit.mpr (((mem_orbit.mp h1).trans he.symm).cons_inv)
    · intro k hk
      exact mem_filter.mpr ⟨mem_orbit.mpr (((mem_orbit.mp hk).cons a).trans he),rfl⟩
    · intro k hk
      have hh := (mem_filter.mp hk).2
      cases k <;> simp_all only [List.take_succ_cons,List.take_zero,List.take_nil,
        List.cons.injEq,and_true,List.tail_cons,reduceCtorEq]
    · intros; rfl
    intro k hk
    have hh := (mem_filter.mp hk).2
    cases k with
    | nil => simp at hh
    | cons b k => simp at hh; subst b; rfl


variable (p : Data)

def Xt : Op where
  toFun f l := match l with
    | a::b::t => if a < b then 0 else
        p.y * f (a::b::t) + p.z * f (b::a::t)
    | _ => 0
  map_add' f g := by
    ext l
    match l with
    | [] | [_] => simp
    | a::b::t => simp; split <;> ring
  map_smul' c f := by
    ext l
    match l with
    | [] | [_] => simp
    | a::b::t => simp; split <;> ring

@[simp] theorem Xt_apply (f : V) (a b : ℕ) (l : Row) :
    Xt p f (a::b::l) = if a < b then 0 else
      p.y * f (a::b::l) + p.z * f (b::a::l) := rfl

def turn : Row → Row
  | a::b::t => b::a::t
  | l => l

theorem X_dual (n : ℕ) : Dual (n+2) (X p) (Xt p) := by
  intro l hl hd f g
  have ht (w : Row) : (turn w).Perm w := by
    match w with
    | [] | [_] => rfl
    | a::b::t => exact .swap _ _ _
  have hh (w : Row) : turn (turn w) = w := by
    match w with
    | [] | [_] | _::_::_ => rfl
  let F : V := fun w => f w * X p g w - Xt p f w * g w
  have h0 : ∑ k ∈ orbit l, F k = ∑ k ∈ orbit l, -F k := by
    have hm (w) (hw : w ∈ orbit l) := mem_orbit.mpr ((ht w).trans (mem_orbit.mp hw))
    apply sum_bij' (fun w _ => turn w) (fun w _ => turn w) hm hm (fun w _ => hh w)
      (fun w _ => hh w)
    intro w hw
    have he := (mem_orbit.mp hw).length_eq.trans hl
    have hn := (mem_orbit.mp hw).nodup_iff.mpr hd
    match w with
    | [] | [_] => simp at he
    | a::b::t =>
      have hab : a ≠ b := by simp at hn; exact hn.1.1
      simp only [F,turn,X_apply,Xt_apply]
      split_ifs <;> first | ring1 | omega
  rw [sum_neg_distrib] at h0
  unfold F at h0
  rw [sum_sub_distrib] at h0
  unfold dot; linarith

def Jt : ℕ → Op
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | n+2 => tailOp (Jt (n+1)) - (Xt p).comp (shift 2 (Jt n))

theorem J_dual (n : ℕ) : Dual n (J p n) (Jt p n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => intro _ _ _ _ _; rfl
    | n+2 =>
      intro l hl hd f g
      have hh := (ih n (by omega)).tail.tail l hl hd f (X p g)
      have ht := X_dual p n l hl hd (shift 2 (Jt p n) f) g
      have he := (ih (n+1) (by omega)).tail l hl hd f g
      simp only [J,Jt,LinearMap.sub_apply,LinearMap.comp_apply,dot,Pi.sub_apply,
        mul_sub,sub_mul,sum_sub_distrib]
      exact congrArg₂ (· - ·) he (hh.trans ht)

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
