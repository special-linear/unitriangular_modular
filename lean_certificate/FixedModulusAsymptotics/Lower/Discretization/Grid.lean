module

public import FixedModulusAsymptotics.Lower.Discretization.Seed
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


def G : ℚ := 10^14

def up (x : ℚ) : ℚ := (⌈x*G⌉ : ℤ) / G

theorem le_up (x : ℚ) : x ≤ up x :=
  (le_div_iff₀ (by norm_num [G] : 0 < G)).mpr (Int.le_ceil _)

def all (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

theorem all_spec {n : ℕ} {f : ℕ → Bool} (h : all n f = true)
    (i : ℕ) (hi : i < n) : f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

structure Book extends Input where
  rows : Table

namespace Book

variable (b : Book)

def z : ℚ := b.Z / 100000
def y : ℚ := b.Y / 100000
def C : ℚ := 1/(1-b.y*(b.B / 100))
def r : ℚ := b.rn / b.rd
def base : ℚ := b.r/(b.z*b.C)
def t (i : ℕ) : ℚ := (b.rows[3*min i b.L]?.getD 0 : ℕ) / G
def w (i : ℕ) : ℚ := (b.rows[3*min i b.L+1]?.getD 0 : ℕ) / G
def f (i : ℕ) : ℚ := if i < b.L then (b.rows[3*i+2]?.getD 0 : ℕ) / G else 1
def size (i : ℕ) : ℚ := b.base^i * b.t i
def ceiling : ℚ := b.w b.L + b.r^b.L * b.t b.L/(2*(1-b.r))

def ok : Bool :=
  decide (0 < b.C ∧ 0 < b.base ∧ 0 < b.r ∧ b.r < 1 ∧ b.z*b.C*b.base = b.r ∧
    b.t 0 = 1 ∧ b.w 0 = 0 ∧ b.C*b.t b.L ≤ b.base*(1-b.r) ∧
    1 ≤ b.C * (1-b.y*b.C*b.ceiling)) &&
  all (b.L+1) (fun i => decide (0 < b.t i ∧ 0 ≤ b.f i ∧ b.f i ≤ 1 ∧
    1 ≤ b.C*b.f i * (1-b.y*b.C*b.w i)))

theorem flat (i : ℕ) (hi : b.L ≤ i) : b.t i = b.t b.L := by simp [t,hi]

theorem full (i : ℕ) (hi : b.L ≤ i) : b.f i = 1 := by simp [f,hi.not_gt]

theorem ok_part (h : b.ok = true) (i : ℕ) (hi : i ≤ b.L) :
    0 < b.t i ∧ 0 ≤ b.f i ∧ b.f i ≤ 1 ∧ 1 ≤ b.C*b.f i * (1-b.y*b.C*b.w i) :=
  of_decide_eq_true (all_spec (Bool.and_eq_true_iff.mp h).2 i (Nat.lt_succ_iff.mpr hi))

noncomputable def Wval (i : ℕ) : ℝ :=
  if i ≤ b.L then b.w i else
    (b.ceiling : ℝ) - (b.r:ℝ)^i * b.t b.L / (2*(1-b.r))

theorem below (i : ℕ) (hi : i ≤ b.L) : b.Wval i = (b.w i : ℝ) := ite_eq_left hi

theorem above (i : ℕ) (hi : b.L ≤ i) : b.Wval i =
    (b.ceiling : ℝ) - (b.r:ℝ)^i * b.t b.L / (2*(1-b.r)) := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [below _ _ le_rfl]
    unfold ceiling
    push_cast; ring
  exact ite_eq_right hi.not_ge

noncomputable def scale (g : b.toInput.good) (h : b.ok = true) : Scale where
  p := b.toInput.data g
  C := b.C
  r := b.r
  base := b.base
  t i := b.t i
  w := b.Wval
  f i := b.f i
  hC := by exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
  hr := by exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.1
  hb := by exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.1
  eq := by
    have hh := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2.2.1
    have hz : (b.toInput.data g).z = (b.z:ℝ) := by simp [Input.data,z]
    rw [hz]; exact_mod_cast hh
  ht i := by
    by_cases hi : i ≤ b.L
    · exact_mod_cast (b.ok_part h _ hi).1
    rw [b.flat _ (by omega)]
    exact_mod_cast (b.ok_part h _ le_rfl).1
  hf i := by
    by_cases hi : i ≤ b.L
    · exact_mod_cast (b.ok_part h _ hi).2.1
    rw [b.full _ (by omega)]; norm_num
  hf' i := by
    by_cases hi : i ≤ b.L
    · exact_mod_cast (b.ok_part h _ hi).2.2.1
    rw [b.full _ (by omega)]; norm_num

end Book

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
