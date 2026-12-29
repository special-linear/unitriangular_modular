module

public import FixedModulusAsymptotics.Lower.Norms.Continuations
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


theorem star_start (hn : 0 < n)
    (hw : ∀ i ∈ (range n).erase 0, s.w i < s.w n)
    (hh : 1 + ∑ i ∈ (range n).erase 0, (s.r^i*s.t i)^2/(4*(s.w n-s.w i)) ≤ s.w n) :
    s.Star n := by
  intro a
  have he := arrow _ _ a (fun i => s.r^i*s.t i) _ (a 0) hw hh
  rw [← add_sum_erase _ _ (mem_range.mpr hn : 0 ∈ range n),
    ← add_sum_erase (range n) (fun j => a j ^ 2) (mem_range.mpr hn)]
  rw [arrows,ite_eq_left rfl]
  refine le_trans (le_of_eq ?_) he
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [arrows,ite_eq_right (mem_erase.mp hi).1]

theorem star_next (hn : 0 < n) (hs : s.Star n)
    (hw : s.w n + s.r^n*s.t n/2 ≤ s.w (n+1)) : s.Star (n+1) := by
  intro a
  rw [sum_range_succ,sum_range_succ,arrows,ite_eq_right hn.ne']
  have hp := mul_pos (pow_pos s.hr n) (s.ht n)
  have he : a 0 ^ 2 ≤ ∑ j ∈ range n, (a j)^2 :=
    single_le_sum (f := fun j => (a j)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hn)
  have hh : 0 ≤ (∑ j ∈ range n, (a j)^2) + a n ^ 2 :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  linarith [hs a,mul_le_mul_of_nonneg_right hw hh,
    mul_le_mul_of_nonneg_left he hp.le,mul_nonneg hp.le (sq_nonneg (a 0 - a n))]

def Threshold (s : Scale) (L : ℕ) := s.t L^2/(s.r*(1-s.r))

def QTest (n : ℕ) (q : ℕ → ℝ) :=
  ∀ i < n, let v := s.f i ^ 2 * (s.r^2*q i+s.t (n-1-i)^2)
           0 < 1-s.gain n i ^ 2*v ∧ v/(1-s.gain n i ^ 2*v) ≤ q (i+1)

variable {L : ℕ}

def clip (L n i : ℕ) := min i L + (i+L-n)

theorem long_Q (hr : s.r < 1)
    (ht : ∀ i ≥ L, s.t i = s.t L) (hf : ∀ i ≥ L, s.f i = 1)
    (hsmall : s.C*s.t L ≤ s.base*(1-s.r))
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hL : q L = s.Threshold L)
    (hQ : s.QTest (2*L) q) (hn : 2*L ≤ n) : s.Q n := by
  refine ⟨q ∘ clip L n,fun _ => hq _,?_⟩
  intro i hi
  by_cases hm : L ≤ i ∧ i+L < n
  · have hh := middle s.hr hr (s.ht L)
      (mul_nonneg (div_nonneg s.hC.le s.hb.le) s.hr.le) (by
        have hp := s.hb
        field_simp
        linarith [mul_le_mul_of_nonneg_right hsmall s.hr.le])
      (le_refl (s.Threshold L))
    have hg : s.gain n i = (s.C/s.base*s.r)/s.r := by
      rw [gain,ht _ hm.1,ht n (by omega)]
      have := s.ht L
      have := s.hr
      field_simp
    simp only [Function.comp_apply,show clip L n i = L by unfold clip; omega,
      show clip L n (i+1) = L by unfold clip; omega,hL,hf _ hm.1,ht (n-1-i) (by omega),
      hg,one_pow,one_mul]
    exact hh
  have hh := hQ (clip L n i) (by unfold clip; omega)
  have he : clip L n (i+1) = clip L n i + 1 := by unfold clip; omega
  have hg : s.gain n i = s.gain (2*L) (clip L n i) := by
    rw [gain,gain,ht n (by omega),ht (2*L) (by omega)]
    by_cases h : i < L
    · rw [show clip L n i = i by unfold clip; omega]
    rw [ht i (by omega),ht (clip L n i) (by unfold clip; omega)]
  have he' : s.f i = s.f (clip L n i) := by
    by_cases h : i < L
    · rw [show clip L n i = i by unfold clip; omega]
    rw [hf i (by omega),hf (clip L n i) (by unfold clip; omega)]
  have ht' : s.t (n-1-i) = s.t (2*L-1-clip L n i) := by
    by_cases h : i < L
    · rw [ht _ (by omega),ht (2*L-1-clip L n i) (by unfold clip; omega)]
    rw [show n-1-i = 2*L-1-clip L n i by unfold clip; omega]
  simp only [Function.comp_apply,he,he',ht',hg]
  exact hh

structure FiniteTests (L : ℕ) : Prop where
  length : 0 < L
  hr : s.r < 1
  t0 : s.t 0 = 1
  w0 : s.w 0 = 0
  flat : ∀ i ≥ L, s.t i = s.t L
  full : ∀ i ≥ L, s.f i = 1
  increment : ∀ i ≥ L, s.w i + s.r^i*s.t i/2 ≤ s.w (i+1)
  resolvents : ∀ i, s.resolvent i
  stars : ∀ i, 0 < i → i ≤ L → s.Star i
  small : s.C*s.t L ≤ s.base*(1-s.r)
  norms : ∀ i, 0 < i → i < 2*L → Bound i (T s.p i) (s.size i) ∨ s.Q i
  ends : ∃ q, (∀ i, 0 ≤ q i) ∧ q L = s.Threshold L ∧ s.QTest (2*L) q

theorem finite_envelope (h : s.FiniteTests L) : Envelope s.p.z s.p.y := by
  apply scale_envelope s _ ⟨s.t L,eventually_atTop.2 ⟨L,fun n hn => (h.flat _ hn).le⟩⟩
  refine ⟨h.t0,h.w0,h.resolvents,?_,?_⟩
  · intro i
    induction i with
    | zero => exact h.stars _ (by omega) h.length
    | succ i ih =>
      by_cases he : i+2 ≤ L
      · exact h.stars _ (by omega) he
      exact s.star_next (by omega) ih (h.increment _ (by omega))
  intro i
  by_cases he : i+1 < 2*L
  · exact h.norms _ (by omega) he
  obtain ⟨q,hq,hL,hQ⟩ := h.ends
  exact Or.inr (s.long_Q h.hr h.flat h.full h.small q hq hL hQ (by omega))

end Scale

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
