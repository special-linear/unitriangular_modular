module

public import FixedModulusAsymptotics.Lower.Norms.Scale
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


namespace Scale

variable (s : Scale) {n j : ℕ}


/-- The order of the scalar recursion in the energy test is the transpose
of the block recurrence. The two boundary terms vanish. -/
def dual (n : ℕ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => s.f i * (s.r * dual n a i + s.t (n-i)*a i)

theorem adjoint (x a v : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hv : v (n+1) = 0)
    (h : ∀ i ≤ n, a i ≤ s.size (n-i)*v i ∧
      v i ≤ s.C*s.f i*(s.size i*x i+s.p.z*v (i+1))) :
    ∑ i ∈ range (n+1), (a i)^2 ≤ s.size (n+1) *
      ∑ i ∈ range (n+1), x i*(s.gain (n+1) i * s.dual n a (i+1)) := by
  let u := s.dual n a
  let E := fun i => s.r * s.base^(n-i) * u i * v i
  have hu : ∀ i, 0 ≤ u i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact mul_nonneg (s.hf _) (add_nonneg (mul_nonneg s.hr.le ih)
        (mul_nonneg (s.ht (n-i)).le (ha i)))
  have he (i : ℕ) (hi : i ∈ range (n+1)) :
      (a i)^2 + (E i - E (i+1)) ≤ s.size (n+1) * (x i*(s.gain (n+1) i * u (i+1))) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨hb,hc⟩ := h i hi'
    have h1 := mul_le_mul_of_nonneg_right hb (ha i)
    have h2 := mul_le_mul_of_nonneg_left hc (mul_nonneg (pow_pos s.hb (n-i)).le
      (add_nonneg (mul_nonneg s.hr.le (hu i)) (mul_nonneg (s.ht (n-i)).le (ha i))))
    have he' : E (i+1) = s.p.z * s.C * s.base^(n-i) * u (i+1) * v (i+1) := by
      by_cases he : n = i
      · subst i; simp [E,hv]
      unfold E
      rw [← s.eq, show n-i = n-(i+1)+1 by omega,pow_succ]
      ring
    have h3 : s.size (n+1)*s.gain (n+1) i =
        s.base^(n-i) * s.C * s.size i := by
      unfold size gain
      rw [pow_succ]
      have ht := s.ht (n+1)
      have hd := s.hb
      field_simp
      rw [mul_assoc (s.C * s.t i),← pow_add,Nat.sub_add_cancel hi']
      ring
    rw [show s.size (n+1) * (x i*(s.gain (n+1) i * u (i+1))) =
      s.size (n+1)*s.gain (n+1) i * x i * u (i+1) by ring,h3,he']
    change a i ^ 2 + (s.r * s.base^(n-i) * u i * v i - _) ≤ _
    rw [show u (i+1) = s.f i * (s.r * u i + s.t (n-i)*a i) by rfl]
    unfold size at h1
    linarith
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_range_sub',← mul_sum] at hh
  have h0 : E 0 = 0 := by simp [E,u,dual]
  simpa only [h0,show E (n+1) = 0 by simp [E,hv],sub_self,add_zero] using hh

theorem scalar (x a v : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hv : v (n+1) = 0)
    (h : ∀ i ≤ n, a i ≤ s.size (n-i)*v i ∧
      v i ≤ s.C*s.f i*(s.size i*x i+s.p.z*v (i+1))) (hq : s.Q (n+1)) :
    ∑ i ∈ range (n+1), (a i)^2 ≤ s.size (n+1)^2 * ∑ i ∈ range (n+1), (x i)^2 := by
  obtain ⟨q,hq,hq'⟩ := hq
  let u := s.dual n a
  have hh := energy (n+1) u a s.f (fun i => s.t (n-i)) (s.gain (n+1)) q s.r
    rfl hq (fun _ _ => rfl) hq'
  let X := ∑ i ∈ range (n+1), (x i)^2
  let A := ∑ i ∈ range (n+1), (a i)^2
  have hx : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have ha' : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hn : A = 0
  · rw [show (∑ i ∈ range (n+1), (a i)^2) = 0 from hn]
    exact mul_nonneg (sq_nonneg _) hx
  have he := s.adjoint x a v ha hv h
  have hb := sum_mul_sq_le_sq_mul_sq (range (n+1)) x (fun i => s.gain (n+1) i * u (i+1))
  apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne ha' (Ne.symm hn))).mp
  change A * A ≤ s.size (n+1)^2 * X * A
  rw [← pow_two,mul_assoc]
  refine (pow_le_pow_left₀ ha' he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hh hx)) (sq_nonneg _)

end Scale

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
