module

public import FixedModulusDiameter.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Finset

set_option autoImplicit false


namespace Traces

/-- Scalar form of the arrow estimate (S). The spare part of each
diagonal bound pays for the mixed term in its row. -/
theorem arrow {ι : Type} (s : Finset ι) (w a b : ι → ℝ) (W x : ℝ)
    (hw : ∀ i ∈ s, w i < W)
    (ht : 1 + ∑ i ∈ s, b i ^ 2 / (4 * (W - w i)) ≤ W) :
    x^2 + ∑ i ∈ s, (w i * a i ^ 2 + b i * x * a i) ≤
      W * (x^2 + ∑ i ∈ s, a i ^ 2) := by
  have hh (i) (hi : i ∈ s) :
      w i * a i ^ 2 + b i * x * a i ≤
        W * a i ^ 2 + b i ^ 2 / (4 * (W - w i)) * x^2 := by
    have h := sub_pos.mpr (hw i hi)
    field_simp
    linarith [sq_nonneg (2*(W-w i)*a i-b i*x)]
  have he := sum_le_sum hh
  rw [sum_add_distrib (f := fun i => W * a i ^ 2),← mul_sum,← sum_mul] at he
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg x)]

/-- W6, one step of (Q), with upward rounding of the certificate q. -/
theorem step {E u x f r t h q q' : ℝ}
    (hE : 0 ≤ E) (hu : u^2 ≤ q*E) (hq : 0 ≤ q)
    (hd : let v := f^2 * (r^2*q+t^2)
          0 < 1-h^2*v ∧ v/(1-h^2*v) ≤ q') :
    let y := f*(r*u+t*x)
    let E' := E + x^2 - (h*y)^2
    0 ≤ E' ∧ y^2 ≤ q'*E' := by
  let v := f^2*(r^2*q+t^2)
  let y := f*(r*u+t*x)
  have hv : 0 ≤ v := by unfold v; positivity
  have cs : (r*u+t*x)^2 ≤ (r^2*q+t^2)*(E+x^2) := by
    by_cases h0 : q = 0
    · have h1 : u = 0 := by subst q; nlinarith
      rw [h1,h0]
      nlinarith [mul_nonneg (sq_nonneg t) hE]
    apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hq (Ne.symm h0))).mp
    linarith [mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ r^2*q+t^2),
      sq_nonneg (r*q*x-t*u)]
  have hy : y^2 ≤ v*(E+x^2) := by
    unfold y v
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left cs (sq_nonneg _)
  obtain ⟨hd,hb⟩ := hd
  change 0 < 1-h^2*v at hd
  change v/(1-h^2*v) ≤ q' at hb
  have he : 0 ≤ E+x^2-(h*y)^2 := by
    linarith [mul_nonneg hd.le (add_nonneg hE (sq_nonneg x)),
      mul_le_mul_of_nonneg_left hy (sq_nonneg h)]
  refine ⟨he,le_trans ?_ (mul_le_mul_of_nonneg_right hb he)⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

/-- W6. The triangular recurrence is a contraction after the test succeeds. -/
theorem energy (n : ℕ) (u x f t h q : ℕ → ℝ) (r : ℝ)
    (hu : u 0 = 0) (hq : ∀ i, 0 ≤ q i)
    (recurrence : ∀ i < n, u (i+1) = f i * (r*u i+t i*x i))
    (test : ∀ i < n, let v := f i ^ 2 * (r^2*q i+t i ^ 2)
                     0 < 1-h i ^ 2*v ∧ v/(1-h i ^ 2*v) ≤ q (i+1)) :
    ∑ i ∈ range n, (h i * u (i+1))^2 ≤ ∑ i ∈ range n, (x i)^2 := by
  let E := fun k => (∑ i ∈ range k, (x i)^2) - ∑ i ∈ range k, (h i * u (i+1))^2
  suffices hh : ∀ k ≤ n, 0 ≤ E k ∧ u k ^ 2 ≤ q k * E k from sub_nonneg.mp (hh n le_rfl).1
  intro k hk
  induction k with
  | zero => simp [E,hu]
  | succ k ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have he : E (k+1) = E k + (x k)^2 - (h k * u (k+1))^2 := by
      unfold E
      rw [sum_range_succ,sum_range_succ]
      ring
    rw [he,recurrence k hk]
    exact step ha hb (hq k) (test k hk)

/-- W7. A middle step sends [0,Q*] back into the same interval. -/
theorem middle {r t s q : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ht : 0 < t) (hs : 0 ≤ s) (h : s*t ≤ r*(1-r))
    (hq : q ≤ t^2/(r*(1-r))) :
    let v := r^2*q+t^2
    0 < 1-(s/r)^2*v ∧ v/(1-(s/r)^2*v) ≤ t^2/(r*(1-r)) := by
  let v := r^2*q+t^2
  have hp := sub_pos.mpr hr'
  have hv : v ≤ t^2/(1-r) := by
    refine (add_le_add_left (mul_le_mul_of_nonneg_left hq (sq_nonneg r)) (t^2)).trans_eq ?_
    field_simp
    ring
  have hm : (s/r)^2*v ≤ 1-r := by
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    have hsq := pow_le_pow_left₀ (by positivity) h 2
    field_simp
    linarith
  have hd : r ≤ 1-(s/r)^2*v := by linarith
  refine ⟨hr.trans_le hd,?_⟩
  apply (div_le_iff₀ (hr.trans_le hd)).mpr
  refine hv.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ t^2/(r*(1-r)))))
  field_simp

end Traces

end UnitriangularModularDiameter.FixedModulus
