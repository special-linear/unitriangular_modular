module

public import FixedModulusAsymptotics.Lower.Norms.Adjoint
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


theorem flow_bound (hT : ∀ i ≤ n, Bound i (T s.p i) (s.size i))
    (hR : ∀ i ≤ n, Bound i (R s.p i) (s.C*s.f i))
    (l : Row) (hl : l.length = n) (hd : l.Nodup) (c : ℕ) (f : V) (hj : j ≤ n) :
    amp l (flow s.p n c f j) ≤ s.C*s.f (n-j) *
      (s.size (n-j)*amp l (pick c j f) +
      s.p.z*(if j = 0 then 0 else amp l (flow s.p n c f (j-1)))) := by
  cases j with
  | zero =>
    simp only [flow,Nat.sub_zero,ite_true,mul_zero,add_zero]
    exact (hR n le_rfl l hl hd _).trans (mul_le_mul_of_nonneg_left (hT n le_rfl l hl hd _)
      (mul_nonneg s.hC.le (s.hf _)))
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [flow]
    have hr := suffix_bound (hR (n-(j+1)) (by omega)) (mul_nonneg s.hC.le (s.hf _)) hj
    have ht := suffix_bound (hT (n-(j+1)) (by omega)) (s.size_pos _).le hj
    refine (hr l hl hd _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg s.hC.le (s.hf _)))
    refine (amp_add _ _ _).trans ?_
    rw [amp_smul _ _ s.p.hz]
    exact add_le_add (ht _ hl hd _) le_rfl

theorem full_step (hT : ∀ i ≤ n, Bound i (T s.p i) (s.size i))
    (hR : ∀ i ≤ n, Bound i (R s.p i) (s.C*s.f i))
    (hq : s.Q (n+1)) : Bound (n+1) (T s.p (n+1)) (s.size (n+1)) := by
  intro u hu hd f
  obtain ⟨c,l,hl,hc,hd',he⟩ := largest hu hd
  let B (g : V) (i : ℕ) := amp l (pick c (n-i) g)
  have he' (g : V) : amp u g ^ 2 = ∑ i ∈ range (n+1), (B g i)^2 := by
    have hh : amp u g = amp (c::l) g := by unfold amp dot; rw [orbit_perm he]
    rw [hh,amp_blocks _ hl hc.notMem,← sum_range_reflect]
    simp [B]
  rw [← sq_le_sq₀ (amp_pos _ _) (mul_nonneg (s.size_pos _).le (amp_pos _ _)),mul_pow,he',he']
  let v (i : ℕ) := if i ≤ n then amp l (flow s.p n c f (n-i)) else 0
  refine s.scalar _ _ v (fun _ => amp_pos _ _) (by simp [v]) ?_ hq
  intro i hi
  simp only [v,ite_eq_left hi,B]
  constructor
  · have hh : amp l (pick c (n-i) (T s.p (n+1) f)) =
        amp l (T s.p (n-i) (flow s.p n c f (n-i))) :=
      amp_congr fun k hk => full_block s.p _ _ (by omega)
        (hk.length_eq.trans hl) (hc.perm hk)
    rw [hh]
    exact prefix_bound (hT (n-i) (by omega)) (s.size_pos _).le
      (T_prefix s.p _) (by omega) l hl hd' _
  have hh := s.flow_bound hT hR l hl hd' c f (show n-i ≤ n by omega)
  rw [Nat.sub_sub_self hi] at hh
  split_ifs at hh ⊢ <;> first | exact hh | omega

def Tests : Prop :=
  s.t 0 = 1 ∧ s.w 0 = 0 ∧ (∀ n, s.resolvent n) ∧ (∀ n, s.Star (n+1)) ∧
  ∀ n, Bound (n+1) (T s.p (n+1)) (s.size (n+1)) ∨ s.Q (n+1)

theorem simultaneous (h : s.Tests) (n : ℕ) :
    Bound n (T s.p n) (s.size n) ∧ Quad n (W s.p n) (s.C*s.w n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      constructor
      · intro l _ _ f
        simp [size,h.1,T]
      · intro l _ _ f
        simp [h.2.1,W,dot]
    | succ n =>
      have ht := fun i (hi : i ≤ n) => (ih i (by omega)).1
      have hw := fun i (hi : i ≤ n) => (ih i (by omega)).2
      have hr := fun i (hi : i ≤ n) => s.R_bound (hw i hi) (h.2.2.1 i)
      exact ⟨(h.2.2.2.2 n).elim id (s.full_step ht hr),s.arrow_step ht hw hr (h.2.2.2.1 n)⟩

end Scale

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
