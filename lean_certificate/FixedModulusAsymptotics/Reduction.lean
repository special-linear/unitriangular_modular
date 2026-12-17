module

public import FixedModulusDiameter.Asymptotics
import FixedModulusDiameter.Lower
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Reduction modulo a divisor and monotonicity of the lower coefficient -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

variable {d m p : ℕ}

private theorem map_word (f : ZMod m →+* ZMod p) (w : Word d) :
    (matrix (w.eval m)).map f = matrix (w.eval p) := by
  induction w with
  | nil =>
    change ((1 : SquareMatrix d m).map f) = (1 : SquareMatrix d p)
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons a w ih =>
    obtain ⟨i,s⟩ := a
    have h := Pivots.word_step (RingHom.id (ZMod p)) i s w
    change matrix (Word.eval ((i,s)::w) p) = _ * matrix (Word.eval w p) at h
    rw [Pivots.word_step f, ih]
    simpa using h.symm

theorem word_distance (u : Unitriangular d m) (w : Word d) :
    (cayleyGraph d m).edist u (u * w.eval m) ≤ (w.length : ℕ∞) := by
  induction w generalizing u with
  | nil => simp [Word.eval]
  | cons a w ih =>
    obtain ⟨i,s⟩ := a
    let v := u * generator m i ^ (s : ℤ)
    have h : (cayleyGraph d m).edist u v ≤ 1 := by
      apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
      by_cases he : u = v
      · exact Or.inr he
      refine Or.inl ((cayleyGraph_adj_iff _ _).mpr ⟨he,i,?_⟩)
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [v]
    rw [show u * Word.eval ((i,s)::w) m = v * Word.eval w m by simp [v,Word.eval,mul_assoc]]
    exact SimpleGraph.edist_triangle.trans ((add_le_add h (ih v)).trans_eq (by simp [add_comm]))

/-- G1. Lift a word for the small modulus, shorten it upstairs, then project it. -/
theorem diameter_dvd (hp : 2 ≤ p) (hpm : p ∣ m) (hm : 2 ≤ m) (hd : 1 ≤ d) :
    diameter d p ≤ diameter d m := by
  have fin (k : ℕ) (hk : 2 ≤ k) : diameter d k ≠ ⊤ := by
    have h := proposition3 (n := d+1) (by omega) hk
    rw [Nat.add_sub_cancel] at h
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  apply SimpleGraph.ediam_le_iff.mpr
  intro u v
  obtain ⟨w, hw, _⟩ := (edist_le_iff_exists_word (u⁻¹*v) (diameter d p).toNat).mp
    (SimpleGraph.edist_le_ediam.trans (ENat.natCast_toNat (fin p hp)).symm.le)
  obtain ⟨z, hz, hl⟩ := (edist_le_iff_exists_word (w.eval m) (diameter d m).toNat).mp
    (SimpleGraph.edist_le_ediam.trans (ENat.natCast_toNat (fin m hm)).symm.le)
  have he : z.eval p = w.eval p := by
    apply Subtype.ext
    apply Units.ext
    change matrix _ = matrix _
    rw [← map_word (ZMod.castHom hpm (ZMod p)), hz, map_word]
  have h := word_distance u z
  rw [he, hw, mul_inv_cancel_left] at h
  exact h.trans (((Nat.cast_le (α := ℕ∞)).mpr hl).trans_eq (ENat.natCast_toNat (fin m hm)))

theorem lowerCoefficient_dvd (hp : 2 ≤ p) (hpm : p ∣ m) (hm : 2 ≤ m) :
    lowerCoefficient p ≤ lowerCoefficient m := by
  apply liminf_le_liminf _ (bounded_lower p) (bounded_upper hm).isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hf := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (proposition3 hn hm)
  have h := ENat.toNat_le_toNat (diameter_dvd hp hpm hm (d := n-1) (by omega)) hf
  unfold D
  exact_mod_cast h

end UnitriangularModularDiameter.FixedModulus
