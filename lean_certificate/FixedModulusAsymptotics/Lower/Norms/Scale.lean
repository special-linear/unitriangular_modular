module

public import FixedModulusAsymptotics.Lower.Operators.Orbit
public import FixedModulusAsymptotics.Lower.Norms.Energy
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


/-- Scaling data for the operator norm estimates. Here base is r/(zC). -/
structure Scale where
  p : Data
  C : ℝ
  r : ℝ
  base : ℝ
  t : ℕ → ℝ
  w : ℕ → ℝ
  f : ℕ → ℝ
  hC : 0 < C
  hr : 0 < r
  hb : 0 < base
  eq : p.z * C * base = r
  ht : ∀ i, 0 < t i
  hf : ∀ i, 0 ≤ f i
  hf' : ∀ i, f i ≤ 1

namespace Scale

variable (s : Scale) {n j : ℕ}

def size (i : ℕ) := s.base^i * s.t i

theorem size_pos (i : ℕ) : 0 < s.size i := mul_pos (pow_pos s.hb _) (s.ht i)

def arrows (a : ℕ → ℝ) (i : ℕ) :=
  if i = 0 then (a 0)^2 else s.w i * (a i)^2 + s.r^i * s.t i * a 0 * a i

def Star (n : ℕ) := ∀ a : ℕ → ℝ,
  ∑ j ∈ range n, s.arrows a j ≤ s.w n * ∑ j ∈ range n, (a j)^2

def resolvent (i : ℕ) :=
  1 ≤ s.C * s.f i * (1-s.p.y*s.C*s.w i)

def gain (n i : ℕ) := s.C * s.t i / (s.base * s.t n)

def Q (n : ℕ) := ∃ q : ℕ → ℝ, (∀ i, 0 ≤ q i) ∧
  ∀ i < n, let v := s.f i ^ 2 * (s.r^2*q i+s.t (n-1-i)^2)
           0 < 1-s.gain n i ^ 2*v ∧ v/(1-s.gain n i ^ 2*v) ≤ q (i+1)

theorem R_bound (hw : Quad n (W s.p n) (s.C*s.w n)) (hr : s.resolvent n) :
    Bound n (R s.p n) (s.C * s.f n) := by
  intro l hl hd f
  let g := R s.p n f
  have he : g = f + s.p.y • W s.p n g := funext (R_eq s.p n f)
  have he' : amp l g ^ 2 = dot l g f + s.p.y * dot l g (W s.p n g) := by
    rw [amp_sq,← dot_smul,← dot_add,← he]
  have hi := mul_le_mul_of_nonneg_left (hw l hl hd g) s.p.hy
  have hh : (1-s.p.y*s.C*s.w n)*amp l g ^ 2 ≤ amp l g * amp l f := by
    linarith [dot_le l g f]
  have hf := mul_nonneg s.hC.le (s.hf n)
  by_cases hz : 0 < amp l g
  · apply (mul_le_mul_iff_right₀ hz).mp
    unfold resolvent at hr
    change amp l g * amp l g ≤ _
    linarith [mul_le_mul_of_nonneg_left hh hf,
      mul_le_mul_of_nonneg_right hr (sq_nonneg (amp l g))]
  exact le_trans (le_of_not_gt hz) (mul_nonneg hf (amp_pos _ _))

theorem prefix_bound {M : Op} {b : ℝ} (h : Bound j M b) (hb : 0 ≤ b)
    (hp : Prefix j M) (hj : j ≤ n) : Bound n M b :=
  (bound_test hb).mpr (((bound_test hb).mp h).left hp hj)

theorem suffix_bound {M : Op} {b : ℝ} (h : Bound (n-j) M b) (hb : 0 ≤ b)
    (hj : j ≤ n) : Bound n (shift j M) b := by
  simpa only [Nat.sub_add_cancel hj] using h.shift hb j

theorem chain_bound (h : ∀ i ≤ n, Bound i (R s.p i) (s.C*s.f i)) (hj : j ≤ n)
    (l : Row) (hl : l.length = n) (hd : l.Nodup) (f : V) :
    amp l (chain s.p n j f) ≤ s.C^(j+1) * amp l f := by
  induction j with
  | zero =>
    rw [chain,pow_one]
    exact (h n le_rfl l hl hd f).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right s.hC.le (s.hf' _)) (amp_pos _ _))
  | succ j ih =>
    rw [chain,LinearMap.comp_apply,pow_succ',mul_assoc]
    have he := suffix_bound (h (n-(j+1)) (by omega)) (mul_nonneg s.hC.le (s.hf _)) hj
    exact (he l hl hd _).trans (mul_le_mul
      (mul_le_of_le_one_right s.hC.le (s.hf' _)) (ih (by omega)) (amp_pos _ _) s.hC.le)


theorem arrow_step (hT : ∀ i ≤ n, Bound i (T s.p i) (s.size i))
    (hW : ∀ i ≤ n, Quad i (W s.p i) (s.C*s.w i))
    (hR : ∀ i ≤ n, Bound i (R s.p i) (s.C*s.f i)) (hs : s.Star (n+1)) :
    Quad (n+1) (W s.p (n+1)) (s.C*s.w (n+1)) := by
  intro u hu hd f
  obtain ⟨c,l,hl,hc,hd',he⟩ := largest hu hd
  let a := fun j => amp l (pick c j f)
  have he' : dot u f (W s.p (n+1) f) =
      ∑ j ∈ range (n+1), dot l (pick c j f)
        (W s.p j (pick c j f) + D s.p n j (pick c 0 f)) := by
    unfold dot
    rw [orbit_perm he,sum_blocks _ hl hc.notMem]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    have hh := mem_orbit.mp hk
    rw [arrow_block s.p _ _ (Nat.le_of_lt_succ (mem_range.mp hj)) (hh.length_eq.trans hl)
      (hc.perm hh)]
    rfl
  have ha : amp u f^2 = ∑ j ∈ range (n+1), (a j)^2 := by
    have hh : amp u f = amp (c::l) f := by unfold amp dot; rw [orbit_perm he]
    rw [hh,amp_blocks _ hl hc.notMem]
  rw [he',ha,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs a) s.hC.le)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [dot_add,arrows]
  by_cases h0 : j = 0
  · subst j
    simp only [W,LinearMap.zero_apply,D,ite_true]
    have hz : dot l (pick c 0 f) 0 = 0 := by simp [dot]
    rw [hz,zero_add]
    refine (dot_le _ _ _).trans ?_
    have hr := (hR n le_rfl l hl hd' (pick c 0 f)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right s.hC.le (s.hf' _)) (amp_pos _ _))
    exact (mul_le_mul_of_nonneg_left hr (amp_pos _ _)).trans_eq (by unfold a; ring)
  rw [ite_eq_right h0,mul_add]
  have hw := (quad_test.mp (hW j hj')).left (W_prefix s.p j) hj'
  refine add_le_add ((quad_test.mpr hw l hl hd' _).trans_eq (by unfold a; ring)) ?_
  refine (dot_le _ _ _).trans ?_
  rw [D_formula,amp_smul _ _ (pow_nonneg s.p.hz _)]
  have ht := prefix_bound (hT j hj') (s.size_pos _).le (T_prefix s.p j) hj'
  have hg := (ht l hl hd' _).trans
    (mul_le_mul_of_nonneg_left (s.chain_bound hR hj' l hl hd' (pick c 0 f)) (s.size_pos _).le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
    (pow_nonneg s.p.hz _)) (amp_pos _ _)).trans_eq ?_
  unfold a size
  rw [← s.eq,mul_pow,mul_pow,pow_succ]
  ring


end Scale

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
