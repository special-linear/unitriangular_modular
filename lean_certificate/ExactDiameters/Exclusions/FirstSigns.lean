module

public import ExactDiameters.Exclusions.Shortlex

/-! # Normalizing the first sign of each free color

A bit in the initial mask exempts a color from normalization. All other
colors can be normalized together if the corresponding diagonal sign
changes fix the target. This preserves even the tie breaking on colors. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Shortlex

open FixedModulus

set_option autoImplicit false

variable {d m : ℕ}

def Normalized : ℕ → Word d → Prop
  | _, [] => True
  | used, (i,t)::w =>
    (used.testBit i.val = false → t = 1) ∧ Normalized (used ||| 2^i.val) w

private def first (i : Fin d) : Word d → ℤˣ
  | [] => 1
  | (j,t)::w => if i = j then t else first i w

private theorem normalize (w : Word d) (s : Fin d → ℤˣ) (used : ℕ)
    (h : ∀ i, used.testBit i.val = false → s i = first i w) :
    Normalized used (w.changeSigns s) := by
  induction w generalizing used with
  | nil => trivial
  | cons l w ih =>
    obtain ⟨j,t⟩ := l
    constructor
    · intro hj
      change s j * t = 1
      rw [h _ hj, first, ite_eq_left rfl]
      rcases Int.units_eq_one_or t with rfl | rfl <;> decide
    · apply ih
      intro i hi
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hi
      rw [h _ hi.1, first, ite_eq_right (fun he => hi.2 (congrArg Fin.val he.symm))]

theorem changeSigns_matrix (w : Word d) (signs : Fin d → ℤˣ) :
    matrix ((w.changeSigns signs).eval m) =
      signDiagonal m signs * matrix (w.eval m) * signDiagonal m signs := by
  obtain ⟨φ, hφ, hroot⟩ := sign_conjugation (m := m) signs
  have hgenerator (c : Fin d) : φ (generator m c) = generator m c ^ (signs c : ℤ) := by
    let simpleRoot : Root d := ⟨(c.castSucc, c.succ), by
      change c.val < c.val + 1
      omega⟩
    have hcolors : simpleRoot.colors = {c} := by
      ext k
      simp only [Root.colors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      change (c.val ≤ k.val ∧ k.val < c.val + 1) ↔ k = c
      rw [← Fin.val_inj]
      omega
    change φ (rootElement simpleRoot (1 : ZMod m)) =
      rootElement simpleRoot (1 : ZMod m) ^ (signs c : ℤ)
    rw [hroot, Root.signMultiplier, hcolors, Finset.prod_singleton, mul_one]
    rcases Int.units_eq_one_or (signs c) with h | h <;> simp [h, rootElement_inv]
  have heval (w : Word d) : (w.changeSigns signs).eval m = φ (w.eval m) := by
    induction w with
    | nil => exact (map_one φ).symm
    | cons a w ih =>
      change (generator m a.1 ^ ((signs a.1 * a.2 : ℤˣ) : ℤ)) * (Word.changeSigns w signs).eval m =
        φ ((generator m a.1 ^ (a.2 : ℤ)) * Word.eval w m)
      rw [map_mul, map_zpow, hgenerator, Units.val_mul, zpow_mul, ih]
  rw [heval, hφ]

/-- Shortlex minimality depends only on the list of colors. -/
theorem suffices_normalized {g : Unitriangular d m} {k : ℕ} (initial : ℕ)
    (fixes : ∀ s : Fin d → ℤˣ, (∀ i, initial.testBit i.val = true → s i = 1) →
      signDiagonal m s * matrix g * signDiagonal m s = matrix g)
    (h : ∀ w : Word d, w.eval m = g → Admissible m w → Normalized initial w →
      w.length ≤ k → False) : Excludes g k := by
  apply suffices_admissible
  intro w hw ha hl
  let s := fun i : Fin d => if initial.testBit i.val then (1 : ℤˣ) else first i w
  have he : (w.changeSigns s).eval m = g := by
    apply matrix_injective
    rw [changeSigns_matrix, hw, fixes s (by intro i hi; simp [s, hi])]
  refine h _ he ?_ (normalize w s initial (by intro i hi; simp [s, hi])) ?_
  · intro v hv
    rw [he, ← hw] at hv
    simpa [Word.changeSigns, Function.comp_def] using ha v hv
  · simpa [Word.changeSigns] using hl

end UnitriangularModularDiameter.Exact.Shortlex
