module

public import FixedModulusAsymptotics.Lower.Operators.Resolvent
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


structure Data where
  z : ℝ
  y : ℝ
  hz : 0 ≤ z
  hy : 0 ≤ y
  hy' : y ≤ 1/4

variable {M N : Op} {a b : ℝ}

def tailOp (M : Op) : Op where
  toFun f l := match l with
    | [] => 0
    | a::u => M (fun v => f (a::v)) u
  map_add' f g := by
    ext l; cases l with
    | nil => simp
    | cons a l => exact congrFun (M.map_add (fun v => f (a::v)) (fun v => g (a::v))) l
  map_smul' c f := by
    ext l; cases l with
    | nil => simp
    | cons a l => exact congrFun (M.map_smul c (fun v => f (a::v))) l

@[simp] theorem tail_cons (M : Op) (f : V) (x : ℕ) (l : Row) :
    tailOp M f (x::l) = M (fun v => f (x::v)) l := rfl

theorem Tri.tail (h : Tri M a) (ha : 0 ≤ a) : Tri (tailOp M) a := by
  intro l
  cases l with
  | nil => exact ⟨0,le_rfl,ha,fun f _ => by rw [zero_mul]; exact le_rfl⟩
  | cons x l =>
    obtain ⟨d,hd,hd',hu⟩ := h l
    exact ⟨d,hd,hd',fun f hf => hu (fun v => f (x::v)) (fun k hk => hf _ (hk.cons x))⟩

def shift : ℕ → Op → Op
  | 0,M => M
  | k+1,M => tailOp (shift k M)

variable (p : Data)

def X : Op where
  toFun f l := match l with
    | a::b::t => if a < b then p.z * f (b::a::t) else p.y * f (a::b::t)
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

@[simp] theorem X_apply (f : V) (a b : ℕ) (l : Row) :
    X p f (a::b::l) = if a < b then p.z * f (b::a::l) else p.y * f (a::b::l) := rfl

theorem X_tri : Tri (X p) p.y := by
  intro l
  match l with
  | [] | [_] => exact ⟨0,le_rfl,p.hy,fun f _ => by rw [zero_mul]; exact le_rfl⟩
  | a::b::l =>
    by_cases h : a < b
    · refine ⟨0,le_rfl,p.hy,fun f hf => ?_⟩
      rw [zero_mul,X_apply,ite_eq_left h]
      exact mul_nonneg p.hz (hf _ (by constructor <;> simp [mass] <;> omega))
    exact ⟨p.y,p.hy,le_rfl,fun f _ => by rw [X_apply,ite_eq_right h]⟩

/-- W counts the empty trace and the traces ending at the left boundary. -/
def W : ℕ → Op
  | 0 => 0
  | n+1 => inv ((tailOp (W n)).comp (X p))

def T : ℕ → Op
  | 0 => LinearMap.id
  | n+1 => (W p (n+1)).comp (tailOp (T n))

def R (n : ℕ) := inv (p.y • W p n)

theorem W_tri (n : ℕ) : Tri (W p n) 2 := by
  induction n with
  | zero =>
    intro l
    exact ⟨0,le_rfl,by norm_num,fun f _ => by rw [zero_mul]; exact le_rfl⟩
  | succ n ih =>
    exact (((ih.tail (by norm_num)).comp (X_tri p) (by norm_num)).inv_spec
      (by linarith [p.hy'])).1

theorem W_eq (n : ℕ) (f : V) (l : Row) :
    W p (n+1) f l = f l + tailOp (W p n) (X p (W p (n+1) f)) l :=
  ((((W_tri p n).tail (by norm_num)).comp (X_tri p) (by norm_num)).inv_spec
    (by linarith [p.hy'])).2 f l

theorem R_tri (n : ℕ) : Tri (R p n) 2 :=
  (((W_tri p n).smul p.hy).inv_spec (by linarith [p.hy'])).1

theorem R_eq (n : ℕ) (f : V) (l : Row) :
    R p n f l = f l + p.y * W p n (R p n f) l :=
  (((W_tri p n).smul p.hy).inv_spec (by linarith [p.hy'])).2 f l

theorem T_tri (n : ℕ) : Tri (T p n) (2^n) := by
  induction n with
  | zero => exact fun _ => ⟨1,by norm_num,by simp,fun _ _ => by rw [one_mul]; exact le_rfl⟩
  | succ n ih =>
    rw [pow_succ']
    exact (W_tri p _).comp (ih.tail (by positivity)) (by norm_num)

@[simp] theorem T_eq (n : ℕ) (f : V) (l : Row) :
    T p (n+1) f l = W p (n+1) (tailOp (T p n) f) l := rfl

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
