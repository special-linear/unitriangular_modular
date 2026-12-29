module

public import FixedModulusAsymptotics.Lower.Norms.Ranks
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

namespace Raw

set_option maxHeartbeats 600000


/-- The numerators of z and y both use denominator 100000. -/
structure Input where
  Z : ℕ
  Y : ℕ
  B : ℕ
  rn : ℕ
  rd : ℕ
  L : ℕ

namespace Input

variable (b : Input)

def good := 0 < b.Z ∧ b.Y ≤ 25000 ∧ 0 < b.rn ∧ b.rn < b.rd ∧ 8 ≤ b.L ∧
  b.Y*b.B < 10000000

noncomputable def data (h : b.good) : Data where
  z := b.Z / 100000
  y := b.Y / 100000
  hz := by positivity
  hy := by positivity
  hy' := by
    have hh : (b.Y : ℝ) ≤ 25000 := by exact_mod_cast h.2.1
    linarith

def matrix (f : Row → ℤ) (l : Row) : ℤ :=
  match l with
  | [] => f []
  | [x] => 100000 * f [x]
  | x::y::u => 100000 * (matrix (fun v => f (x::v)) (y::u) -
      if x < y then b.Z * matrix (fun v => f (y::x::v)) u
      else b.Y * matrix (fun v => f (x::y::v)) u)

def transpose (f : Row → ℤ) (l : Row) : ℤ :=
  match l with
  | [] => f []
  | [x] => 100000 * f [x]
  | x::y::u => 100000 * (transpose (fun v => f (x::v)) (y::u) -
      if x < y then 0 else b.Y * transpose (fun v => f (x::y::v)) u +
        b.Z * transpose (fun v => f (y::x::v)) u)

theorem matrix_spec (h : b.good) (l : Row) (f : Row → ℤ) :
    (b.matrix f l : ℝ) = 100000^l.length * J (b.data h) l.length (fun w => f w) l := by
  induction l using List.twoStepInduction generalizing f with
  | nil => simp [matrix,J]
  | singleton x => simp [matrix,J]
  | cons_cons x y u it ih =>
    let p := b.data h
    let F : V := fun w => f w
    have he : (fun k => X p F (x::y::k)) =
        if x < y then p.z • (fun k => F (y::x::k)) else p.y • (fun k => F (x::y::k)) := by
      ext k; simp only [X_apply]; split <;> rfl
    rw [matrix,Int.cast_mul,Int.cast_sub,ih]
    simp only [List.length_cons,J_step]
    change _ = _ * (_ - J p _ (fun k => X p F (x::y::k)) _)
    rw [he]
    split <;> rw [Int.cast_mul,it,map_smul] <;>
      simp only [Pi.smul_apply,smul_eq_mul,Int.cast_natCast,Int.cast_ofNat,p,F,data,pow_succ] <;> ring

theorem transpose_spec (h : b.good) (l : Row) (f : Row → ℤ) :
    (b.transpose f l : ℝ) = 100000^l.length * Jt (b.data h) l.length (fun w => f w) l := by
  induction l using List.twoStepInduction generalizing f with
  | nil => simp [transpose,Jt]
  | singleton x => simp [transpose,Jt]
  | cons_cons x y u it ih =>
    rw [transpose,Int.cast_mul,Int.cast_sub,ih]
    simp only [List.length_cons,Jt,LinearMap.sub_apply,Pi.sub_apply,LinearMap.comp_apply,tail_cons,
      Xt_apply,shift]
    split <;>
      simp only [Int.cast_add,Int.cast_mul,it,Int.cast_zero,Int.cast_natCast,Int.cast_ofNat,data,
        pow_succ] <;> ring

end Input

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
