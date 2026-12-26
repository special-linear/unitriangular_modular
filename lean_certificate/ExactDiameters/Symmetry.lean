module

public import ExactDiameters.Metric
public import UnitriangularModularDiameter.Selectors
public import Mathlib.Data.Fin.Rev

/-! # The four orientations and diagonal sign changes -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

open FixedModulus.Binary

set_option autoImplicit false

variable {d m : ℕ} {g h : Unitriangular d m}

theorem matrix_injective : Function.Injective (matrix (d := d) (m := m)) :=
  fun _ _ he => Subtype.ext (Units.ext he)

theorem matrix_letter (i : Fin d) (z : ℤ) :
    matrix (X (m := m) i z) = Matrix.transvection i.castSucc i.succ (z : ZMod m) := by
  unfold X generator
  rw [← rootElement_one_zpow]
  rfl

/-- Prepending a signed power adds a multiple of the following row.
Right multiplication acts on columns by `FixedModulus.Binary.col` and `other`. -/
theorem row_update (g : Unitriangular d m) (i : Fin d) (z : ℤ) (r j : Fin (d+1)) :
    matrix (X i z * g) r j = matrix g r j +
      if r = i.castSucc then (z : ZMod m) * matrix g i.succ j else 0 := by
  change (matrix (X (m := m) i z) * matrix g) r j = _
  rw [matrix_letter]
  by_cases hr : r = i.castSucc
  · rw [hr, ite_eq_left rfl, Matrix.transvection_mul_apply_same]
  · rw [ite_eq_right hr, add_zero,
      Matrix.transvection_mul_apply_of_ne (i := i.castSucc) (j := i.succ) _ _ hr]

/-- Reflection in the antidiagonal, sending entry (i,j) to (n+1-j,n+1-i)
in one-based coordinates. -/
def reflect (A : SquareMatrix d m) : SquareMatrix d m :=
  A.transpose.submatrix Fin.rev Fin.rev

theorem reflect_mul (A B : SquareMatrix d m) :
    reflect (A * B) = reflect B * reflect A := by
  unfold reflect
  rw [Matrix.transpose_mul]
  exact (Matrix.submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm

theorem reflect_reflect (A : SquareMatrix d m) : reflect (reflect A) = A := by
  ext i j
  change A i.rev.rev j.rev.rev = _
  rw [Fin.rev_rev, Fin.rev_rev]

theorem reflect_letter (i : Fin d) (z : ℤ) :
    reflect (matrix (X (m := m) i z)) = matrix (X i.rev z) := by
  rw [matrix_letter, matrix_letter]
  ext r c
  simp only [reflect, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.transvection,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.rev_inj,
    ← Fin.rev_succ, ← Fin.rev_castSucc]
  simp only [Fin.rev_eq_iff]
  simp only [and_comm, eq_comm]

/-- Reflection reverses both the order of the letters and the color numbering. -/
def reflectedWord (w : Word d) : Word d :=
  w.reverse.map fun a => (a.1.rev, a.2)

theorem reflect_eval (w : Word d) :
    matrix ((reflectedWord w).eval m) = reflect (matrix (w.eval m)) := by
  induction w with
  | nil =>
    change (1 : SquareMatrix d m) = reflect 1
    ext i j
    simp [reflect, Matrix.one_apply]
  | cons a w ih =>
    have he : reflectedWord (a :: w) = reflectedWord w ++ [(a.1.rev,a.2)] := by
      simp [reflectedWord]
    rw [he, Word.eval_append]
    change matrix ((reflectedWord w).eval m) * matrix (X a.1.rev (a.2 : ℤ) * 1) =
      reflect (matrix (X a.1 (a.2 : ℤ)) * matrix (Word.eval w m))
    rw [mul_one, ih, reflect_mul, reflect_letter]

theorem length_reflect (he : matrix h = reflect (matrix g)) :
    wordLength h = wordLength g := by
  have aux {a b : Unitriangular d m} (hab : matrix b = reflect (matrix a)) :
      wordLength b ≤ wordLength a := by
    obtain ⟨w, hw, hl⟩ := shortest_word a
    apply (wordLength_le_iff _ _).mpr
    refine ⟨reflectedWord w, matrix_injective ?_, by simp [reflectedWord, hl]⟩
    rw [reflect_eval, hw, hab]
  exact le_antisymm (aux he) (aux (by rw [he, reflect_reflect]))

theorem length_signs (s : Fin d → ℤˣ)
    (he : matrix h = signDiagonal m s * matrix g * signDiagonal m s) :
    wordLength h = wordLength g := by
  obtain ⟨φ, hφ, hroot⟩ := sign_conjugation (m := m) s
  have aux (a : Unitriangular d m) : wordLength (φ a) ≤ wordLength a := by
    let r (i : Fin d) : Root d := ⟨(i.castSucc,i.succ), by simp [Fin.lt_def]⟩
    let t (i : Fin d) := (r i).signMultiplier s
    have step (i : Fin d) (z : ℤˣ) :
        φ (generator m i ^ (z : ℤ)) = generator m i ^ ((↑(t i * z)) : ℤ) := by
      unfold generator
      rw [← rootElement_one_zpow, hroot, ← rootElement_one_zpow, Units.val_mul, Int.cast_mul]
    obtain ⟨w, rfl, hl⟩ := shortest_word a
    apply (wordLength_le_iff _ _).mpr
    refine ⟨w.changeSigns t, ?_, by simp [Word.changeSigns, hl]⟩
    simp only [Word.changeSigns, Word.eval, map_list_prod, List.map_map, Function.comp_def, step]
  have hg : h = φ g := matrix_injective (he.trans (hφ g).symm)
  have hh : g = φ h := by
    apply matrix_injective
    rw [hφ, he, ← mul_assoc, ← mul_assoc, signDiagonal_mul_self, one_mul, mul_assoc,
      signDiagonal_mul_self, mul_one]
  exact le_antisymm (hg.symm ▸ aux g) (hh.symm ▸ aux h)

/-- An orientation allows inversion, reflection, both operations, or neither. -/
def Orientation (g h : Unitriangular d m) : Prop :=
  h = g ∨ h = g⁻¹ ∨ matrix h = reflect (matrix g) ∨ matrix h = reflect (matrix g⁻¹)

theorem Orientation.length_eq (ho : Orientation g h) : wordLength h = wordLength g := by
  rcases ho with rfl | rfl | he | he
  · rfl
  · exact length_inv g
  · exact length_reflect he
  · exact (length_reflect he).trans (length_inv g)

/-- A representative is obtained by orienting the matrix and then conjugating
by a diagonal sign matrix. -/
def Represents (g h : Unitriangular d m) : Prop :=
  ∃ (y : Unitriangular d m) (s : Fin d → ℤˣ), Orientation g y ∧
    matrix h = signDiagonal m s * matrix y * signDiagonal m s

theorem Represents.length_eq (hr : Represents g h) : wordLength h = wordLength g := by
  obtain ⟨y, s, ho, he⟩ := hr
  exact (length_signs s he).trans ho.length_eq

end UnitriangularModularDiameter.Exact
