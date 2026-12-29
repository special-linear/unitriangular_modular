module

public import FixedModulusAsymptotics.Upper.Schedules.Certificate
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Row deletion and the quadratic bound on diameter -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Paths

open Binary

variable {d m : ℕ}

/-- A common quadratic estimate for the row constructions. -/
theorem of_cost {m a b : ℕ} (K : ℕ) (ha : 0 < a)
    (h : ∀ (d : ℕ) (g : Unitriangular d m),
      ∃ n, Cost g n ∧ a*n ≤ b*d^2 + K*d) :
    upperCoefficient m ≤ (b : ℝ) / a := by
  have ht := linear_limit ((b : ℝ)/a) ((K : ℝ)/a)
  refine (limsup_le_limsup ?_ (bounded_lower m).isCoboundedUnder_le
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let d := n-1
  let M := (b*d^2 + K*d)/a
  have he : diameter d m ≤ (M : ℕ∞) := by
    apply SimpleGraph.ediam_le_iff.mpr
    intro x y
    obtain ⟨l,hl,hb⟩ := h d (x⁻¹*y)
    have hM : l ≤ M := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hb)
    simpa using hl.weaken hM x
  have hh := Nat.mul_le_mul_left a (ENat.toNat_le_of_le_natCast he)
  have h' := hh.trans (Nat.mul_div_le _ _)
  have hd : d ≤ n := Nat.sub_le _ _
  have hb : a*(diameter d m).toNat ≤ b*n^2 + K*n := h'.trans (by gcongr)
  have hc : (a : ℝ)*D n m ≤ b*(n : ℝ)^2 + K*n := by unfold D; exact_mod_cast hb
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < a by positivity)).mp
  exact hc.trans_eq (by field_simp)

namespace Cert

variable (c : Cert)

def scale := c.scales*c.a
def overhead := 2*(c.scale*(2*c.modulus) + c.scales*100)

/-- Delete the current first active row using a word for its entries.
The variable k counts the remaining edges. -/
private theorem reduce (h : c.valid = true) [NeZero c.modulus] (k : ℕ)
    (hk : k ≤ d) (g : Unitriangular d c.modulus) (hg : Fixed (d-k) g) :
    ∃ n : ℕ, Cost g n ∧ 2*c.scale*n ≤ c.b*k^2 + c.overhead*k := by
  induction k generalizing g with
  | zero =>
    rw [Nat.sub_zero] at hg
    have he : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      change matrix g i j = (1 : SquareMatrix d c.modulus) i j
      by_cases hi : i.val < d
      · rw [hg i hi]
      by_cases he : j = i
      · subst j; rw [matrix_diagonal, Matrix.one_apply_eq]
      rw [matrix_of_lt g (show j < i by omega), Matrix.one_apply_ne (Ne.symm he)]
    rw [he]
    exact ⟨0,trivialCost,by simp⟩
  | succ k ih =>
    let r : Fin d := ⟨d-(k+1),by omega⟩
    obtain ⟨u,n,hu,hc,hn⟩ := c.cost h (List.ofFn fun j : Fin (d-r.val-1) =>
      matrix g r.castSucc ⟨r.val+2+j.val,by omega⟩)
    rw [List.length_ofFn, show d-r.val-1 = k by simp [r]; omega] at hn
    obtain ⟨V,hv,hf,hr⟩ := Chain.row r g hu hc
    have hh : Fixed (d-k) (g * V⁻¹) := by
      intro i hi
      by_cases hlt : i.val < r.val
      · exact (hg.mul hf.inv) i hlt
      have he : i = r.castSucc := Fin.ext (by simp [r] at *; omega)
      subst i
      exact row_cancel _ hr.symm
    obtain ⟨l,hl,hb⟩ := ih (by omega) _ hh
    have hh' := hl.mul hv
    rw [inv_mul_cancel_right] at hh'
    refine ⟨_,hh',?_⟩
    change c.scale * n ≤ _ at hn
    rw [overhead] at hb ⊢
    nlinarith [Nat.zero_le c.b]

theorem upper (h : c.valid = true) :
    upperCoefficient c.modulus ≤ (c.b : ℝ) / (2 * (c.scales * c.a : ℕ)) := by
  obtain ⟨⟨hm,ha,hs,_,_⟩,_,_,_⟩ := c.spec h
  let _ : NeZero c.modulus := ⟨by omega⟩
  have hh := of_cost (a := 2*c.scale) (b := c.b) (m := c.modulus) c.overhead
    (by unfold scale; positivity) (fun d g =>
      c.reduce h d le_rfl g (by intro i hi; omega))
  simpa only [Nat.cast_mul,Nat.cast_ofNat,scale] using hh

end Cert

end Paths

end UnitriangularModularDiameter.FixedModulus
