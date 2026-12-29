module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Cycle
import FixedModulusAsymptotics.Upper.Windows.Finish
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}

variable {L N b t : ℕ} {u v w : ℚ}

variable {x y : List Col} {z : Col} {Z : Columns}

open Module

variable {S q : ℕ}


def linear (L q k : ℕ) : ℚ := extra L q k + (2*k*budget 3 (2*k):ℕ)

theorem linear_ge (L q k : ℕ) : 0 ≤ linear L q k :=
  add_nonneg (extra_ge L q k) (by positivity)

theorem account {x t n m : ℕ} (ht : t ≤ k) (ht' : t ≤ S) (hk : 0 < k) (hx : x = S+k)
    (hn : (n:ℚ) ≤ speed L q k*(k+(t:ℚ))*S+extra L q k)
    (hm : (m:ℚ) ≤ speed L q k/2*((S-t:ℕ):ℚ)^2+linear L q k*(S-t:ℕ)) :
    ((m+n:ℕ):ℚ) ≤ speed L q k/2*(x:ℚ)^2+linear L q k*x := by
  have ha : (1:ℚ) ≤ k+t := by exact_mod_cast show 1 ≤ k+t by omega
  have hb : extra L q k ≤ linear L q k*(k+(t:ℚ)) :=
    (show extra L q k ≤ linear L q k from le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (linear_ge _ _ _) ha)
  have hc : (t:ℚ)^2 ≤ (k:ℚ)^2 := by gcongr
  rw [Nat.cast_sub ht'] at hm
  rw [hx,Nat.cast_add,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hc (speed_ge L q k)]

/-- Sum the variable batch sizes in a matrix with b active edges. -/
theorem total (hL : 0 < L) (hq : cutoff L q) (hk : 0 < k)
    (b : ℕ) (hb : b ≤ j.val) (hg : Fixed (j.val-b) g) (ht : Tail j.val g) :
    ∃ n, Cost g n ∧ (n:ℚ) ≤ speed L q k/2*(b:ℚ)^2+linear L q k*b := by
  induction b using Nat.strong_induction_on generalizing g j with
  | ind b ih =>
    by_cases h : b ≤ 2*k
    · obtain ⟨n,hn,hh⟩ := Window.short _ _ _ h hb g hg ht
      refine ⟨n,hn,?_⟩
      have hh' : (n:ℚ) ≤ (2*k*budget 3 (2*k):ℕ)*(b:ℚ) := by exact_mod_cast hh
      have := speed_ge L q k
      exact hh'.trans ((mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (extra_ge L q k)) (Nat.cast_nonneg _)).trans
          (le_add_of_nonneg_left (by positivity)))
    let p : I := ⟨j.val-b+k,by omega⟩
    have hp : j.val-b+k = p.val := rfl
    obtain ⟨H,n,j',hH,hT,hr,hu,hj',hn⟩ := batch hL hq hk hg ht hp (by omega)
    obtain ⟨m,hm,hm'⟩ := ih (j'.val-p.val) (by omega) (j := j') (by omega)
      (g := H) (by rw [show j'.val-(j'.val-p.val) = p.val by omega]; exact hH) hT
    rw [show j'.val-p.val = (j.val-p.val)-(j.val-j'.val) by omega] at hm'
    exact ⟨_,hr _ hm,account (by omega) (by omega) hk (by omega) hn hm'⟩

theorem upper_speed (hL : 0 < L) (hq : cutoff L q) (hk : 0 < k) :
    upperCoefficient 3 ≤ (speed L q k : ℝ)/2 := by
  have ht := linear_limit ((speed L q k : ℝ)/2) (linear L q k)
  refine (limsup_le_limsup ?_ (bounded_lower 3).isCoboundedUnder_le
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let d := n-1
  let B := speed L q k/2*(n:ℚ)^2+linear L q k*n
  have hb : 0 ≤ B := by
    have := linear_ge L q k
    have := speed_ge L q k
    unfold B; positivity
  have he : diameter d 3 ≤ (⌊B⌋₊ : ℕ∞) := by
    apply SimpleGraph.ediam_le_iff.mpr
    intro x y
    obtain ⟨l,hl,hb'⟩ := total hL hq hk d (j := Fin.last d) le_rfl (g := x⁻¹*y)
      (by intro i hi; simp at hi) (by intro i hi; simp at hi; omega)
    have hd : (d:ℚ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hd' : (l:ℚ) ≤ B := by
      have := speed_ge L q k
      have := linear_ge L q k
      apply hb'.trans; unfold B; gcongr
    simpa using hl.weaken (Nat.le_floor hd') x
  have hd : ((diameter d 3).toNat:ℚ) ≤ B :=
    (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast he)).trans (Nat.floor_le hb)
  have hc : D n 3 ≤ (speed L q k:ℝ)/2*(n:ℝ)^2+(linear L q k:ℝ)*n := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hd
    unfold B at hh
    push_cast at hh
    exact hh
  rw [div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by field_simp)

/-- First take the upper limit over matrix sizes. For each fixed L the
threshold q is fixed while the prefix width K tends to infinity. Finally
send L to infinity. -/
theorem upper : upperCoefficient 3 ≤ 81409/101262 := by
  have h (L : ℕ) (hL : 0 < L) :
      upperCoefficient 3 ≤ (rho:ℝ)/2 + (11/2)/(L:ℝ) := by
    obtain ⟨q,hq⟩ := exists_nat_gt (4*(fund L+40)*L)
    apply ge_of_tendsto (linear_limit ((rho:ℝ)/2 + (11/2)/(L:ℝ)) (((fund L:ℝ)+2*q)/2))
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine (upper_speed hL (q := q) hq.le hk).trans_eq ?_
    unfold speed; push_cast; ring
  have he := ge_of_tendsto (linear_limit ((rho:ℝ)/2) (11/2))
    (show ∀ᶠ L : ℕ in atTop, upperCoefficient 3 ≤ (rho:ℝ)/2 + (11/2)/(L:ℝ) from
      (eventually_ge_atTop 1).mono (fun L hL => h L hL))
  exact he.trans_eq (by norm_num [rho])

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
