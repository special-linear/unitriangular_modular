module

public import ExactDiameters.Exclusions.ParityProjection
public import ExactDiameters.Exclusions.NormalizedSearch

/-! # Excluding short words with two projected columns and fixed first signs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ParityColumns

open FixedModulus FixedModulus.Binary Shortlex

set_option autoImplicit false

private def engine {a : ByteArray} (ha : valid table a size = true) :
    NormalizedSearch.Engine 5 9 Entries where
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

/-- Negating any of the four outer colors preserves the two entries of
order two. The middle coefficient stays fixed because its sign is free
in the search. -/
theorem target_fixed {g : G}
    (h : ∀ i j : Fin 6, i < j → (i = 2 ∧ j = 3) ∨ -matrix g i j = matrix g i j)
    (s : Fin 5 → ℤˣ) (hs : s 2 = 1) :
    signDiagonal 10 s * matrix g * signDiagonal 10 s = matrix g := by
  apply NormalizedSearch.fixed_of_signs
  intro i j hij
  rcases h i j hij with ⟨rfl,rfl⟩ | he
  · left
    have hc : Root.colors (⟨(2,3), by decide⟩ : Root 5) = {2} := by decide +kernel
    rw [Root.signMultiplier, hc, Finset.prod_singleton, hs]
  · exact .inr he

theorem excludes {g : G} {budget depth : ℕ}
    (hg : pack g = target 4) (hi : pack g⁻¹ = target 6)
    (fixes : ∀ s : Fin 5 → ℤˣ, s 2 = 1 → signDiagonal 10 s * matrix g * signDiagonal 10 s = matrix g)
    (hc : certificate budget depth = true) : Excludes g budget := by
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp hc
  apply NormalizedSearch.excludes (engine ha) 4 (fun s hs => fixes s (hs 2 (by decide)))
  change check _ budget 0 4 5 0 (pack g) (pack g⁻¹) = true
  rw [hg, hi]
  exact hc

end UnitriangularModularDiameter.Exact.ParityColumns
