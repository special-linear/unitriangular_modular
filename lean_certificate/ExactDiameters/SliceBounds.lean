module

public import Slices

/-! # Checking an interval from pointwise bounds -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Slices

set_option autoImplicit false

theorem of_points {p : Nat → Bool} {s n d : Nat}
    (h : ∀ i, s ≤ i → i < s+n → p i = true) : Slices.all p s n d = true := by
  induction d generalizing s n with
  | zero =>
    rw [Slices.all]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Slices.serial,h (s+n) (by omega) (by omega),Bool.true_and]
      exact ih fun i hi hu => h i hi (by omega)
  | succ d ih =>
    rw [Slices.all,Slices.both,Bool.and_eq_true]
    exact ⟨ih (fun i hi hu => h i (by omega) (by omega)),
      ih (fun i hi hu => h i hi (by omega))⟩

end UnitriangularModularDiameter.Exact.Slices
