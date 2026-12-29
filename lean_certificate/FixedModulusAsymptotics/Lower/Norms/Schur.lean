module

public import FixedModulusAsymptotics.Lower.Norms.Transpose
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


variable (p : Data) {n : ℕ} {l : Row} {B : ℝ}

theorem T_pos (f : V) (h : ∀ k, k.Perm l → 0 ≤ f k) : 0 ≤ T p n f l := by
  classical
  let g : V := fun k => if k.Perm l then f k else 0
  rw [T_local p n l f g (by intro k hk; simp [g,hk])]
  exact (T_tri p n).pos _ (by intro k; unfold g; split; exact h _ ‹_›; exact le_rfl) _

/-- Two positive vectors suffice. The third, b, is recovered as J a. -/
def Witness (n : ℕ) (l : Row) (B : ℝ) (a v : V) :=
  ∀ k, k.Perm l → 0 < a k ∧ 0 < J p n a k ∧
    a k ≤ Jt p n v k ∧ v k ≤ B^2 * J p n a k

theorem pointwise (f a : V) (ha : 0 < a l) (hl : l.length = n)
    (hb : ∀ k, k.Perm l → 0 < J p n a k) :
    (T p n f l)^2 ≤ a l * T p n (fun k => (f k)^2 / J p n a k) l := by
  let g : V := fun k => (f k)^2 / J p n a k
  let t := T p n f l
  let r := a l
  have hh : 0 ≤ T p n (r^2 • g - (2*r*t) • f + t^2 • (J p n a)) l := by
    apply T_pos
    intro k hk
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,g]
    have hp := hb k hk
    field_simp
    linarith [sq_nonneg (r*f k-t*J p n a k)]
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,T_J p a hl] at hh
  apply (mul_le_mul_iff_right₀ ha).mp
  change r * t ^ 2 ≤ r * (r * T p n g l)
  unfold t r at *
  linarith

theorem schur (hl : l.length = n) (hd : l.Nodup) (hB : 0 ≤ B)
    (a v : V) (h : Witness p n l B a v) (f : V) :
    amp l (T p n f) ≤ B * amp l f := by
  let g : V := fun k => (f k)^2 / J p n a k
  rw [← sq_le_sq₀ (amp_pos _ _) (mul_nonneg hB (amp_pos _ _)),mul_pow,amp_sq,amp_sq]
  calc
    _ ≤ dot l (Jt p n v) (T p n g) := by
      apply sum_le_sum
      intro k hk
      have he := mem_orbit.mp hk
      obtain ⟨ha,_,hv,_⟩ := h k he
      rw [← pow_two]
      refine (pointwise p f a ha (he.length_eq.trans hl) (fun u hu => (h u (hu.trans he)).2.1)).trans ?_
      exact mul_le_mul_of_nonneg_right hv (T_pos p g fun u hu =>
        div_nonneg (sq_nonneg _) (h u (hu.trans he)).2.1.le)
    _ = dot l v g := by
      rw [← J_dual p n l hl hd]
      exact dot_congr _ fun k hk => J_T p _ (hk.length_eq.trans hl)
    _ ≤ _ := by
      unfold dot
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hh := h k (mem_orbit.mp hk)
      refine (mul_le_mul_of_nonneg_right hh.2.2.2
        (div_nonneg (sq_nonneg (f k)) hh.2.1.le)).trans_eq ?_
      have he := hh.2.1
      field_simp

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
