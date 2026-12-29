module

public import FixedModulusAsymptotics.Lower.Operators.Operators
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


variable {M N : Op} {a : ℝ} {f g : V} {l : Row}

def Local (M : Op) := ∀ (l : Row) (f g : V), (∀ k, k.Perm l → f k = g k) → M f l = M g l

theorem Local.comp (h : Local M) (g : Local N) : Local (M.comp N) := by
  intro l f u he
  exact h l _ _ (fun k hk => g k _ _ (fun w hw => he w (hw.trans hk)))

theorem Local.smul (h : Local M) (a : ℝ) : Local (a • M) := by
  intro l f u he
  exact congrArg (a * ·) (h l f u he)

theorem Local.tail (h : Local M) : Local (tailOp M) := by
  intro l f g he
  cases l with
  | nil => rfl
  | cons a l => exact h l _ _ (fun k hk => he _ (hk.cons a))

theorem Local.unique (h : Local M) (hm : Tri M a) (ha : a < 1)
    (he : ∀ k, k.Perm l → f k - M f k = g k - M g k) : f l = g l := by
  classical
  let x : V := f-g
  have hx (k : Row) (hk : k.Perm l) : x k = M x k := by
    unfold x
    rw [map_sub,Pi.sub_apply,Pi.sub_apply]
    linarith [he k hk]
  suffices hh : ∀ k, k.Perm l → x k = 0 from sub_eq_zero.mp (hh l .rfl)
  intro k
  induction k using (measure mass).wf.induction with
  | h k ih =>
    intro hk
    let u : V := fun w => if w.Perm k then x w else 0
    have hu : M u k = x k := (h k u x (fun w hw => by simp [u,hw])).trans (hx k hk).symm
    have hp : u k = x k := by simp [u]
    have hz (w : Row) (hw : Below k w) : u w = 0 := by
      unfold u
      split
      · exact ih w hw.2 (List.Perm.trans ‹_› hk)
      rfl
    obtain ⟨d,_,hd,hd'⟩ := hm k
    have hh := hd' u (fun w hw => (hz w hw).symm.le)
    have hg := hd' (-u) (by intro w hw; simp [hz w hw])
    rw [map_neg,Pi.neg_apply,Pi.neg_apply,hu,hp] at hg
    rw [hu,hp] at hh
    have he : (1-d)*x k = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left (by linarith)

theorem Local.inv (h : Local M) (hm : Tri M a) (ha : a ≤ 1/2) : Local (Path.inv M) := by
  intro l f g he
  apply h.unique hm (by linarith)
  intro k hk
  have hi := (hm.inv_spec ha).2
  linarith [hi f k,hi g k,he k hk]

variable (p : Data)

theorem X_local : Local (X p) := by
  intro l f g he
  match l with
  | [] | [_] => rfl
  | a::b::t => simp only [X_apply,he _ (List.Perm.swap a b t),he _ (List.Perm.refl _)]

theorem W_local (n : ℕ) : Local (W p n) := by
  induction n with
  | zero => intro l f g he; rfl
  | succ n ih =>
    exact (ih.tail.comp (X_local p)).inv
      (((W_tri p n).tail (by norm_num)).comp (X_tri p) (by norm_num)) (by linarith [p.hy'])

theorem R_local (n : ℕ) : Local (R p n) :=
  ((W_local p n).smul p.y).inv ((W_tri p n).smul p.hy) (by linarith [p.hy'])

theorem T_local (n : ℕ) : Local (T p n) := by
  induction n with
  | zero => exact fun l _ _ he => he l .rfl
  | succ n ih => exact (W_local p _).comp ih.tail

theorem W_unique (n : ℕ)
    (he : ∀ k, k.Perm l → g k = f k + tailOp (W p n) (X p g) k) :
    g l = W p (n+1) f l := by
  apply ((W_local p n).tail.comp (X_local p)).unique
    (((W_tri p n).tail (by norm_num)).comp (X_tri p) (by norm_num)) (by linarith [p.hy'])
  intro k hk
  simp only [LinearMap.comp_apply]
  linarith [he k hk,W_eq p n f k]

theorem R_unique (n : ℕ) (he : ∀ k, k.Perm l → g k = f k + p.y * W p n g k) :
    g l = R p n f l := by
  apply ((W_local p n).smul p.y).unique ((W_tri p n).smul p.hy) (by linarith [p.hy'])
  intro k hk
  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  linarith [he k hk,R_eq p n f k]

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
