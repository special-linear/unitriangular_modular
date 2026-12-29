module

public import ExactDiameters.Symmetry
import UnitriangularModularDiameter.Interleavings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Reducing the middle three entries in size five -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m : ℕ}

/-- Normalize the two inner adjacent entries by signs and reflection.
Inversion together with sign changes exchanges h with b*c-h. -/
def Normalized (g : Unitriangular 4 m) : Prop :=
  let b := matrix g 1 2
  let c := matrix g 2 3
  let h := matrix g 1 3
  b.val ≤ c.val ∧ c.val ≤ q m ∧ h.val ≤ (b*c-h).val

private theorem sign_choice (hm : 2 ≤ m) (x : ZMod m) :
    ∃ a : ℤˣ, (((a : ℤ) : ZMod m) * x).val ≤ q m := by
  let _ : NeZero m := ⟨by omega⟩
  by_cases hx : x.val ≤ q m
  · exact ⟨1, by simpa using hx⟩
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  let _ : NeZero x := ⟨hn⟩
  refine ⟨-1, ?_⟩
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
    one_mul, ZMod.val_neg_of_ne_zero]
  unfold q at *
  omega

private theorem signs (g : Unitriangular 4 m) (a b : ℤˣ) :
    ∃ (y : Unitriangular 4 m) (s : Fin 4 → ℤˣ),
      matrix y = signDiagonal m s * matrix g * signDiagonal m s ∧
      matrix y 1 2 = ((a : ℤ) : ZMod m) * matrix g 1 2 ∧
      matrix y 2 3 = ((b : ℤ) : ZMod m) * matrix g 2 3 ∧
      matrix y 1 3 = ((a : ℤ) : ZMod m) * (b : ℤ) * matrix g 1 3 := by
  let s : Fin 4 → ℤˣ := fun i => if i = 1 then a else b
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := m) s
  let r : Root 4 := ⟨(1,2),by decide⟩
  let t : Root 4 := ⟨(2,3),by decide⟩
  let u : Root 4 := ⟨(1,3),by decide⟩
  refine ⟨φ g,s,hφ g,?_,?_,?_⟩
  · have he : r.signMultiplier s = a := by
      rw [Root.signMultiplier, show r.colors = {1} by decide, Finset.prod_singleton]; rfl
    rw [hφ]
    exact he ▸ signDiagonal_entry s (matrix g) r
  · have he : t.signMultiplier s = b := by
      rw [Root.signMultiplier, show t.colors = {2} by decide, Finset.prod_singleton]; rfl
    rw [hφ]
    exact he ▸ signDiagonal_entry s (matrix g) t
  · have he : u.signMultiplier s = a*b := by
      rw [Root.signMultiplier, show u.colors = {1,2} by decide,
        Finset.prod_insert (by decide), Finset.prod_singleton]; rfl
    have hu := signDiagonal_entry s (matrix g) u
    rw [he, Units.val_mul, Int.cast_mul] at hu
    rw [hφ]
    exact hu

private theorem inverse_middle (g : Unitriangular 4 m) :
    matrix g⁻¹ 1 2 = -matrix g 1 2 ∧ matrix g⁻¹ 2 3 = -matrix g 2 3 ∧
    matrix g⁻¹ 1 3 = matrix g 1 2 * matrix g 2 3 - matrix g 1 3 := by
  have hinv (i : Fin 4) : firstSuperdiagonal g⁻¹ i = -firstSuperdiagonal g i := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← firstSuperdiagonal_mul, inv_mul_cancel]
    exact Matrix.one_apply_ne (by simp [Fin.ext_iff])
  have he := (first_two_superdiagonals_mul g g⁻¹).2 ⟨1,by decide⟩
  rw [mul_inv_cancel,hinv] at he
  change (1 : SquareMatrix 4 m) 1 3 =
    matrix g⁻¹ 1 3 + matrix g 1 2 * -matrix g 2 3 + matrix g 1 3 at he
  rw [Matrix.one_apply_ne (by decide), mul_neg] at he
  exact ⟨hinv 1, hinv 2, by linear_combination -he⟩

private theorem sort_middle (g x : Unitriangular 4 m) (hx : x = g ∨ x = g⁻¹)
    (a b : ℤˣ) (B C H : ZMod m)
    (hb : B = ((a : ℤ) : ZMod m) * matrix x 1 2)
    (hc : C = ((b : ℤ) : ZMod m) * matrix x 2 3)
    (hh : H = ((a : ℤ) : ZMod m) * (b : ℤ) * matrix x 1 3)
    (ub : B.val ≤ q m) (uc : C.val ≤ q m) (uh : H.val ≤ (B*C-H).val) :
    ∃ y, Represents g y ∧ Normalized y := by
  rcases le_total B.val C.val with h | h
  · obtain ⟨y,s,hy,hyb,hyc,hyh⟩ := signs x a b
    have ho : Orientation g x := hx.imp_right Or.inl
    refine ⟨y, ⟨x,s,ho,hy⟩, ?_⟩
    simp only [Normalized, hyb, hyc, hyh, ← hb, ← hc, ← hh]
    exact ⟨h,uc,uh⟩
  · obtain ⟨w, hw, _⟩ := shortest_word x
    let r := (reflectedWord w).eval m
    have hr : matrix r = reflect (matrix x) := by rw [← hw]; exact reflect_eval w
    have ho : Orientation g r := by
      right; right
      rcases hx with e | e <;> rw [e] at hr
      · exact Or.inl hr
      · exact Or.inr hr
    obtain ⟨y,s,hy,hyc,hyb,hyh⟩ := signs r b a
    refine ⟨y, ⟨r,s,ho,hy⟩, ?_⟩
    have h1 : matrix r 1 2 = matrix x 2 3 := by rw [hr]; rfl
    have h2 : matrix r 2 3 = matrix x 1 2 := by rw [hr]; rfl
    have h3 : matrix r 1 3 = matrix x 1 3 := by rw [hr]; rfl
    rw [h1, ← hc] at hyc
    rw [h2, ← hb] at hyb
    rw [h3, mul_comm ((b : ℤ) : ZMod m), ← hh] at hyh
    simp only [Normalized, hyb, hyc, hyh, mul_comm C B]
    exact ⟨h,ub,uh⟩

theorem normalize (hm : 2 ≤ m) (g : Unitriangular 4 m) :
    ∃ y, Represents g y ∧ Normalized y := by
  obtain ⟨a,ha⟩ := sign_choice hm (matrix g 1 2)
  obtain ⟨b,hb⟩ := sign_choice hm (matrix g 2 3)
  let B := ((a : ℤ) : ZMod m) * matrix g 1 2
  let C := ((b : ℤ) : ZMod m) * matrix g 2 3
  let H := ((a : ℤ) : ZMod m) * (b : ℤ) * matrix g 1 3
  rcases le_total H.val (B*C-H).val with h | h
  · exact sort_middle g g (.inl rfl) a b B C H rfl rfl rfl ha hb h
  · obtain ⟨hx,hy,hz⟩ := inverse_middle g
    apply sort_middle g g⁻¹ (.inr rfl) (-a) (-b) B C (B*C-H) _ _ _ ha hb
    · simpa only [sub_sub_cancel] using h
    · simp [hx,B]
    · simp [hy,C]
    · simp only [hz,B,C,H,Units.val_neg,Int.cast_neg]; ring

end UnitriangularModularDiameter.Exact.Insertion
