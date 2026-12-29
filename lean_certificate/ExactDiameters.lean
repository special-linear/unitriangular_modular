module

public import ExactDiameters.Sweeps
public import ExactDiameters.Insertion
public import ExactDiameters.Lower
public import ExactDiameters.Upper

/-!
# Exact diameters for small unitriangular groups

In `diameter_n_mod_m`, n is the matrix size. The first argument of
`diameter` is n − 1, the number of adjacent generators. The metric gives
cost one to each generator and its inverse.

The equalities combine a lower witness with a coverage or insertion proof.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

/-- Each triple records the matrix size, the modulus and the diameter,
in that order. -/
def exactValues : List (ℕ × ℕ × ℕ) :=
  [(5, 17, 32), (5, 18, 36), (5, 19, 36), (5, 20, 40),
   (6, 7, 25), (6, 8, 28), (6, 9, 27), (6, 10, 32), (6, 11, 30), (6, 12, 34),
   (7, 4, 30), (7, 5, 30), (7, 6, 34), (7, 7, 34),
   (8, 3, 32), (8, 4, 38), (8, 5, 38),
   (9, 2, 43), (9, 3, 40),
   (10, 2, 53),
   (11, 2, 64)]

/-- Every entry gives the diameter for adjacent generators and their
inverses. The generators are indexed by the gaps between consecutive
rows, so a matrix with `n` rows has `n - 1` generator indices. -/
theorem diameter_of_mem {n m k : ℕ} (h : (n, m, k) ∈ exactValues) :
    diameter (n - 1) m = k := by
  suffices ∀ v ∈ exactValues, diameter (v.1 - 1) v.2.1 = v.2.2 from this (n, m, k) h
  simp only [exactValues, List.forall_mem_cons]
  exact ⟨diameter_5_mod_17, diameter_5_mod_18, diameter_5_mod_19,
    diameter_5_mod_20, diameter_6_mod_7, diameter_6_mod_8,
    diameter_6_mod_9, diameter_6_mod_10, diameter_6_mod_11,
    diameter_6_mod_12, diameter_7_mod_4, diameter_7_mod_5,
    diameter_7_mod_6, diameter_7_mod_7, diameter_8_mod_3,
    diameter_8_mod_4, diameter_8_mod_5, diameter_9_mod_2,
    diameter_9_mod_3, diameter_10_mod_2, diameter_11_mod_2, List.forall_mem_nil _⟩

end UnitriangularModularDiameter.Exact
