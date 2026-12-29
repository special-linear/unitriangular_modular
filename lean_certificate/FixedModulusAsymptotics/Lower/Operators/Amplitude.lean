module

public import FixedModulusAsymptotics.Lower.Operators.Flow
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


def orbit (l : Row) := l.permutations.toFinset

@[simp] theorem mem_orbit {k l : Row} : k ∈ orbit l ↔ k.Perm l := by
  simp [orbit,List.mem_permutations]

def dot (l : Row) (f g : V) := ∑ k ∈ orbit l, f k * g k

def amp (l : Row) (f : V) := Real.sqrt (dot l f f)

theorem dot_add (l : Row) (f g h : V) :
    dot l f (g+h) = dot l f g + dot l f h := by simp [dot,mul_add,sum_add_distrib]

theorem dot_smul (l : Row) (f g : V) (a : ℝ) : dot l f (a • g) = a * dot l f g := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem dot_comm (l : Row) (f g : V) : dot l f g = dot l g f := by
  simp only [dot,mul_comm]

@[simp] theorem amp_pos (l : Row) (f : V) : 0 ≤ amp l f := Real.sqrt_nonneg _

theorem amp_sq (l : Row) (f : V) : amp l f ^ 2 = dot l f f :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem dot_le (l : Row) (f g : V) : dot l f g ≤ amp l f * amp l g := by
  have hh : dot l f g ^ 2 ≤ (amp l f * amp l g)^2 := by
    rw [mul_pow,amp_sq,amp_sq]
    simpa only [dot,pow_two] using sum_mul_sq_le_sq_mul_sq (orbit l) f g
  nlinarith [mul_nonneg (amp_pos l f) (amp_pos l g)]

theorem amp_add (l : Row) (f g : V) : amp l (f+g) ≤ amp l f + amp l g := by
  have hh : amp l (f+g)^2 = amp l f^2 + 2 * dot l f g + amp l g^2 := by
    rw [amp_sq,amp_sq,amp_sq,dot_add,dot_comm l (f+g),dot_add,dot_comm l (f+g),
      dot_add,dot_comm l g f]
    ring
  nlinarith [dot_le l f g,amp_pos l f,amp_pos l g]

theorem amp_smul (l : Row) (f : V) {a : ℝ} (ha : 0 ≤ a) : amp l (a • f) = a * amp l f := by
  have hh : amp l (a • f)^2 = (a * amp l f)^2 := by
    rw [mul_pow,amp_sq,amp_sq,dot_smul,dot_comm,dot_smul]
    ring
  exact (sq_eq_sq₀ (amp_pos _ _) (mul_nonneg ha (amp_pos _ _))).mp hh

theorem amp_congr {l : Row} {f g : V} (he : ∀ k, k.Perm l → f k = g k) : amp l f = amp l g :=
  congrArg Real.sqrt (sum_congr rfl fun k hk => by rw [he k (mem_orbit.mp hk)])

theorem dot_congr (f : V) {l : Row} {g h : V} (he : ∀ k, k.Perm l → g k = h k) :
    dot l f g = dot l f h :=
  sum_congr rfl fun k hk => by rw [he k (mem_orbit.mp hk)]

def Bound (n : ℕ) (M : Op) (b : ℝ) :=
  ∀ (l : Row), l.length = n → l.Nodup → ∀ f : V, amp l (M f) ≤ b * amp l f

def Quad (n : ℕ) (M : Op) (b : ℝ) :=
  ∀ (l : Row), l.length = n → l.Nodup → ∀ f : V, dot l f (M f) ≤ b * amp l f ^ 2

def Test (n : ℕ) (M : Op) (H : ℝ → ℝ → ℝ) :=
  ∀ (l : Row), l.length = n → l.Nodup → ∀ f : V, ∑ k ∈ orbit l, H (f k) (M f k) ≤ 0

variable {n : ℕ} {M : Op} {b : ℝ}

theorem quad_test : Quad n M b ↔ Test n M (fun x y => x*y - b*(x*x)) := by
  simp only [Test,Quad,sum_sub_distrib,← mul_sum,sub_nonpos,amp_sq,dot]

theorem bound_test (hb : 0 ≤ b) : Bound n M b ↔ Test n M (fun x y => y*y - b^2*(x*x)) := by
  unfold Test Bound
  apply forall_congr'; intro l
  apply forall_congr'; intro _
  apply forall_congr'; intro _
  apply forall_congr'; intro f
  rw [← sq_le_sq₀ (amp_pos _ _) (mul_nonneg hb (amp_pos _ _)),mul_pow,amp_sq,amp_sq,
    sum_sub_distrib,← mul_sum,sub_nonpos]
  rfl

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
