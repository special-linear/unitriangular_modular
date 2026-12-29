module

public import ExactDiameters.Threshold

/-!
# Projection distances and removal of the last column

A local distance table gives both a lower bound and a shortest lift.
Stripping any lift gives a necessary test on a smaller group. Passing that
test alone carries no assertion that the original element is long.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

open FixedModulus.Binary

set_option autoImplicit false

variable {d m k : ℕ} {S : Type*}

/-- The zero fiber can contain many matrices. Descent on projected states
must lift to a single left letter from any state in the predecessor fiber. -/
structure DistanceTable (p : Unitriangular d m → S) (f : S → ℕ) : Prop where
  start : f (p 1) = 0
  zero : ∀ s, f s = 0 → s = p 1
  step : ∀ g (i : Fin d) (s : ℤˣ), f (p (X i (s : ℤ) * g)) ≤ f (p g) + 1
  descend : ∀ x, 0 < f x → ∃ y, f y + 1 = f x ∧
    ∀ g, p g = y → ∃ (i : Fin d) (s : ℤˣ), p (X i (s : ℤ) * g) = x

variable {p : Unitriangular d m → S} {f : S → ℕ}

theorem DistanceTable.lower (ht : DistanceTable p f) (w : Word d) :
    f (p (w.eval m)) ≤ w.length := by
  induction w with
  | nil => exact ht.start.le
  | cons a w ih => exact (ht.step _ a.1 a.2).trans (Nat.succ_le_succ ih)

theorem DistanceTable.lift (ht : DistanceTable p f) (x : S) :
    ∃ w : Word d, p (w.eval m) = x ∧ w.length = f x := by
  suffices ∀ n y, f y = n → ∃ w : Word d, p (w.eval m) = y ∧ w.length = n from
    this _ x rfl
  intro n
  induction n with
  | zero => exact fun y hy => ⟨[], (ht.zero y hy).symm, rfl⟩
  | succ n ih =>
    intro y hy
    obtain ⟨z,hz,step⟩ := ht.descend y (by omega)
    obtain ⟨w, hw, hl⟩ := ih z (by omega)
    obtain ⟨i,s,he⟩ := step _ hw
    exact ⟨(i,s) :: w, he, by simp [hl]⟩

/-- The label of a state is the minimum word length over its whole fiber. -/
theorem DistanceTable.minimum (ht : DistanceTable p f) (x : S) :
    IsLeast {r | ∃ g, p g = x ∧ wordLength g = r} (f x) := by
  have bound (g) (hg : p g = x) : f x ≤ wordLength g := by
    obtain ⟨w, hw, hl⟩ := shortest_word g
    rw [← hg, ← hl, ← hw]
    exact ht.lower w
  obtain ⟨w, hw, hl⟩ := ht.lift x
  exact ⟨⟨w.eval m, hw, le_antisymm ((length_le_of_eval rfl).trans_eq hl) (bound _ hw)⟩,
    by rintro _ ⟨g, hg, rfl⟩; exact bound g hg⟩

/-- Omit the fixed bottom entry 1. -/
def lastColumn (g : Unitriangular d m) : Fin d → ZMod m :=
  fun i => matrix g i.castSucc (Fin.last d)

/-- Deleting the final row and column. -/
noncomputable def leading (g : Unitriangular (d+1) m) : Unitriangular d m :=
  ofUpper fun i j => matrix g i.castSucc j.castSucc

/-- The same word acting on the leading block of a matrix one size larger. -/
def extendWord (w : Word d) : Word (d+1) :=
  w.map fun a => (a.1.castSucc, a.2)

theorem extend_leading (w : Word d) (i j : Fin (d+1)) :
    matrix ((extendWord w).eval m) i.castSucc j.castSucc = matrix (w.eval m) i j := by
  induction w generalizing i with
  | nil =>
    change (1 : SquareMatrix (d+1) m) i.castSucc j.castSucc = (1 : SquareMatrix d m) i j
    simp [Matrix.one_apply]
  | cons a w ih =>
    change matrix (X a.1.castSucc (a.2 : ℤ) * (extendWord w).eval m) i.castSucc j.castSucc =
      matrix (X a.1 (a.2 : ℤ) * Word.eval w m) i j
    rw [row_update, row_update, ← Fin.castSucc_succ, ih, ih]
    simp only [Fin.castSucc_inj]

theorem extend_last (w : Word d) (i : Fin (d+1)) :
    lastColumn ((extendWord w).eval m) i = 0 := by
  unfold lastColumn
  induction w generalizing i with
  | nil => exact Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne
  | cons a w ih =>
    change matrix (X a.1.castSucc (a.2 : ℤ) * (extendWord w).eval m) i.castSucc _ = 0
    rw [row_update, ← Fin.castSucc_succ, ih, ih]
    simp

theorem lastColumn_mul {g h : Unitriangular d m} (a : Unitriangular d m)
    (he : lastColumn g = lastColumn h) : lastColumn (a * g) = lastColumn (a * h) := by
  funext i
  change (matrix a * matrix g) i.castSucc (Fin.last d) =
    (matrix a * matrix h) i.castSucc (Fin.last d)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg (matrix a i.castSucc j * ·) ?_
  cases j using Fin.lastCases with
  | last => rw [matrix_diagonal, matrix_diagonal]
  | cast j => exact congrFun he j

/-- The leading block left after removing a word with the prescribed column. -/
noncomputable def residualBlock (v : Word (d+1)) (g : Unitriangular (d+1) m) : Unitriangular d m :=
  leading ((v.eval m)⁻¹ * g)

theorem strip_eval {g : Unitriangular (d+1) m} {v : Word (d+1)} {w : Word d}
    (hv : lastColumn (v.eval m) = lastColumn g) (hw : w.eval m = residualBlock v g) :
    Word.eval (v ++ extendWord w) m = g := by
  rw [Word.eval_append, ← eq_inv_mul_iff_mul_eq]
  have hc := lastColumn_mul (v.eval m)⁻¹ hv
  rw [inv_mul_cancel] at hc
  apply ext_upper
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      change lastColumn ((extendWord w).eval m) i = lastColumn _ i
      rw [extend_last, ← hc]
      exact (Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne).symm
    | cast j =>
      rw [extend_leading, hw, residualBlock, leading, ofUpper_entry _ (show i < j from hij)]

theorem length_le_strip {g : Unitriangular (d+1) m} {v : Word (d+1)}
    (hv : lastColumn (v.eval m) = lastColumn g) :
    wordLength g ≤ v.length + wordLength (residualBlock v g) := by
  obtain ⟨w, hw, hl⟩ := shortest_word (residualBlock v g)
  simpa only [List.length_append, extendWord, List.length_map, hl] using
    length_le_of_eval (strip_eval hv hw)

/-- Every orientation and every permitted lift must pass the smaller test.
An upper bound on the smaller diameter also bounds the lift cost from below. -/
theorem High.strip {g y : Unitriangular (d+1) m} {v : Word (d+1)}
    (hg : High k g) (ho : Orientation g y) (hv : lastColumn (v.eval m) = lastColumn y)
    (ht : v.length ≤ k) : High (k - v.length) (residualBlock v y) := by
  obtain ⟨w, hw, hl⟩ := shortest_word (residualBlock v y)
  exact (hg.orient ho).residual (strip_eval hv hw)
    (by simp only [List.length_append, extendWord, List.length_map, hl]) ht

theorem High.cost_lower {g y : Unitriangular (d+1) m} {v : Word (d+1)} {r : ℕ}
    (hg : High k g) (ho : Orientation g y) (hv : lastColumn (v.eval m) = lastColumn y)
    (hr : diameter d m ≤ (r : ℕ∞)) : k - r ≤ v.length := by
  have hk := (hg.orient ho).1.trans (length_le_strip hv)
  have := diameter_le_iff.mp hr (residualBlock v y)
  omega

/-- A set of necessary tests in one smaller dimension can be reused with
any selection of column lifts. The predicate `useLift` selects which to try. -/
def ColumnTests (smaller : ℕ → Unitriangular d m → Prop)
    (useLift : Unitriangular (d+1) m → Word (d+1) → Prop)
    (k : ℕ) (g : Unitriangular (d+1) m) : Prop :=
  ∀ y, Orientation g y → ∀ v, useLift y v → lastColumn (v.eval m) = lastColumn y →
    v.length ≤ k → smaller (k - v.length) (residualBlock v y)

/-- To certify coverage, it suffices to cover all survivors of the column
tests and their prescribed depth of neighbor tests. -/
theorem Covers.of_columns {keys : List ℕ} {smaller : ℕ → Unitriangular d m → Prop}
    (necessary : ∀ t y, High t y → smaller t y)
    (useLift : Unitriangular (d+1) m → Word (d+1) → Prop) (depth : ℕ)
    (survivors : ∀ g, Neighborhood (ColumnTests smaller useLift) depth k g →
      ∃ a ∈ keys, Represents g (ofKey (d+1) m a)) : Covers (d+1) m k keys := by
  intro g hg
  apply survivors
  apply neighborhood_sound _ depth hg
  intro t x hx y ho v _ hv ht
  exact necessary _ _ (hx.strip ho hv ht)

end UnitriangularModularDiameter.Exact
