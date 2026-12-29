module

public import ExactDiameters.Exclusions.MixedProjection
public import ExactDiameters.Exclusions.NormalizedSearch

/-! # Excluding short words with mixed-modulus columns and fixed first signs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.MixedColumns

open FixedModulus FixedModulus.Binary Shortlex

set_option autoImplicit false

private def engine {a : ByteArray} (ha : valid table a size = true) :
    NormalizedSearch.Engine 6 5 Entries where
  pack := pack
  left := left
  right := right
  left_pack := left_pack
  right_pack := right_pack
  p := fun b => dist a (key (row b))
  q := fun b => dist a (key (row (reflect b)))
  lower := projection_lower ha
  other := reverse_lower ha
  nonzero := fun b => b != zero
  start := by rfl
  check := check a
  zero := by
    intro mask used last prev
    have h0 := (wordLength_le_iff (1 : G) 0).mpr ⟨[], rfl, le_rfl⟩
    have hz := Nat.eq_zero_of_le_zero ((projection_lower ha 1).trans h0)
    have hr := Nat.eq_zero_of_le_zero ((reverse_lower ha 1).trans h0)
    rw [check, hz, hr, pack_one]
    rfl
  step := by
    intro k mask used last prev b c
    rw [check]
    rfl

/-- Every diagonal sign change fixes a target whose strict entries
are all killed by two. -/
theorem target_fixed {g : G}
    (h : ∀ i j : Fin 7, i < j → -matrix g i j = matrix g i j)
    (s : Fin 6 → ℤˣ) :
    signDiagonal 6 s * matrix g * signDiagonal 6 s = matrix g := by
  exact NormalizedSearch.fixed_of_signs s fun i j hij => .inr (h i j hij)

theorem excludes {g : G} {budget depth : ℕ}
    (hg : pack g = target) (hi : g⁻¹ = g)
    (fixes : ∀ s : Fin 6 → ℤˣ, signDiagonal 6 s * matrix g * signDiagonal 6 s = matrix g)
    (hc : certificate budget depth = true) : Excludes g budget := by
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp hc
  apply NormalizedSearch.excludes (engine ha) 0 (fun s _ => fixes s)
  change check _ budget 0 0 6 0 (pack g) (pack g⁻¹) = true
  rw [hi, hg]
  exact hc

end UnitriangularModularDiameter.Exact.MixedColumns
