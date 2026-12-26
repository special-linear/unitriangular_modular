module

public import ExactDiameters.Metric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Constructing unitriangular matrices from strict upper entries -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

variable {d m : ℕ}

/-- Only entries strictly above the diagonal are read. -/
noncomputable def ofUpper (a : Fin (d+1) → Fin (d+1) → ZMod m) : Unitriangular d m :=
  let A : SquareMatrix d m := Matrix.of fun i j =>
    if i < j then a i j else (1 : SquareMatrix d m) i j
  have ht : A.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [A, not_lt_of_gt h, h.ne.symm]
  have hd : ∀ i, A i i = 1 := by intro i; simp [A]
  have hu : IsUnit A.det := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  let g := Matrix.GeneralLinearGroup.mk'' A hu
  ⟨g, (mem_unitriangularSubgroup_iff g).mpr ⟨ht,hd⟩⟩

theorem ofUpper_entry (a : Fin (d+1) → Fin (d+1) → ZMod m) {i j : Fin (d+1)}
    (h : i < j) : matrix (ofUpper a) i j = a i j :=
  ite_eq_left h

/-- Two group elements agree as soon as their strict upper triangles agree. -/
theorem ext_upper {g h : Unitriangular d m}
    (he : ∀ i j, i < j → matrix g i j = matrix h i j) : g = h := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  change matrix g i j = matrix h i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact he i j hij
  · rw [matrix_diagonal, matrix_diagonal]
  · rw [matrix_of_lt _ hji, matrix_of_lt _ hji]

/-- Column order with the first entry least significant. In column j (zero-based),
there are j choose 2 preceding digits. Valid keys are below m ^ ((d+1) choose 2). -/
noncomputable def ofKey (d m key : ℕ) : Unitriangular d m :=
  ofUpper fun i j => ((key / m ^ (j.val.choose 2 + i.val) : ℕ) : ZMod m)

end UnitriangularModularDiameter.Exact
