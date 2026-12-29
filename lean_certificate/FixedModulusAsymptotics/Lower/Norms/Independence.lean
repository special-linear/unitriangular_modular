module

public import FixedModulusAsymptotics.Lower.Norms.TailTests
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


variable (p : Data) {n : ℕ} {l : Row}

/-- Signed path recurrence, with the leftmost incident edge chosen last. -/
def J : ℕ → Op
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | n+2 => tailOp (J (n+1)) - (shift 2 (J n)).comp (X p)

@[simp] theorem J_step (f : V) (x y : ℕ) (u : Row) (n : ℕ) :
    J p (n+2) f (x::y::u) = J p (n+1) (fun k => f (x::k)) (y::u) -
      J p n (fun k => X p f (x::y::k)) u := rfl

theorem J_local (n : ℕ) : Local (J p n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => exact fun l _ _ he => he l .rfl
    | n+2 =>
      intro l f g he
      simp only [J,LinearMap.sub_apply,Pi.sub_apply]
      exact congrArg₂ (· - ·) ((ih (n+1) (by omega)).tail l f g he)
        (((ih n (by omega)).tail.tail.comp (X_local p)) l f g he)

/-- Removing the left boundary of a trace after summing all traces ending there. -/
theorem J_W (f : V) (hl : l.length = n+1) :
    J p (n+1) (W p (n+1) f) l = tailOp (J p n) f l := by
  induction n generalizing f l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      change W p 1 f _ = f _
      rw [W_eq,tail_cons]
      simp [W]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases l with
      | nil => simp at hl
      | cons b l =>
        simp only [List.length_cons,Nat.succ.injEq] at hl
        rw [J_step,tail_cons]
        let g := fun k => X p (W p (n+2) f) (a::k)
        have he : (fun k => W p (n+2) f (a::k)) =
            (fun k => f (a::k)) + W p (n+1) g := by
          ext k
          exact W_eq p (n+1) f (a::k)
        rw [he,map_add,Pi.add_apply,ih g (by simp [hl] : (b::l).length = n+1),tail_cons]
        exact add_sub_cancel_right _ _

theorem J_T (f : V) (hl : l.length = n) : J p n (T p n f) l = f l := by
  induction n generalizing f l with
  | zero => rfl
  | succ n ih =>
    rw [T,LinearMap.comp_apply,J_W p _ hl]
    cases l with
    | nil => simp at hl
    | cons a l =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      exact ih (fun w => f (a::w)) hl

theorem T_J (f : V) (hl : l.length = n) : T p n (J p n f) l = f l := by
  induction n generalizing l f with
  | zero => rfl
  | succ n ih =>
    symm
    rw [T_eq]
    apply W_unique
    intro k hk
    have hh := hk.length_eq.trans hl
    cases k with
    | nil => simp at hh
    | cons a k =>
      simp only [List.length_cons,Nat.succ.injEq] at hh
      rw [tail_cons,tail_cons]
      have he : ∀ w, w.Perm k → J p (n+1) f (a::w) =
          J p n (fun v => f (a::v) - W p n (fun u => X p f (a::u)) v) w := by
        intro w hw
        have hn := hw.length_eq.trans hh
        cases n with
        | zero => simp [J,W]
        | succ n =>
          cases w with
          | nil => simp at hn
          | cons b w =>
            rw [J_step,show (fun v => f (a::v) - W p (n+1) (fun u => X p f (a::u)) v) =
              (fun v => f (a::v)) - W p (n+1) (fun u => X p f (a::u)) by rfl,
              map_sub,Pi.sub_apply,J_W p _ hn]
            rfl
      rw [T_local p n k _ _ he,ih _ hh,sub_add_cancel]

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
