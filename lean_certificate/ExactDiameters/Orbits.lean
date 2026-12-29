module

public import ExactDiameters.Threshold

/-! # Transporting representatives through inverses, reflections and signs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

variable {d m : ℕ} {g h y z : Unitriangular d m}

theorem reflected_inverse (he : matrix h = reflect (matrix g)) :
    matrix h⁻¹ = reflect (matrix g⁻¹) := by
  have hh : matrix h⁻¹ * matrix h = 1 :=
    congrArg matrix (inv_mul_cancel h)
  have hg : matrix g⁻¹ * matrix g = 1 :=
    congrArg matrix (inv_mul_cancel g)
  have hone : reflect (1 : SquareMatrix d m) = 1 := by
    ext i j
    simp [reflect, Matrix.one_apply]
  calc
    _ = matrix h⁻¹ * (matrix h * reflect (matrix g⁻¹)) := by
      rw [he, ← reflect_mul, hg, hone, mul_one]
    _ = _ := by rw [← mul_assoc, hh, one_mul]

theorem Represents.of_inv (hr : Represents g⁻¹ z) : Represents g z := by
  obtain ⟨y,s,ho,hs⟩ := hr
  refine ⟨y,s,?_,hs⟩
  rcases ho with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (by simpa using h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl (by simpa using h)))

theorem Represents.of_reflect (hr : Represents h z)
    (he : matrix h = reflect (matrix g)) : Represents g z := by
  obtain ⟨y,s,ho,hs⟩ := hr
  refine ⟨y,s,?_,hs⟩
  rcases ho with rfl|rfl|h'|h'
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr (reflected_inverse he)))
  · rw [he, reflect_reflect] at h'
    exact Or.inl (matrix_injective h')
  · rw [reflected_inverse he, reflect_reflect] at h'
    exact Or.inr (Or.inl (matrix_injective h'))

/-- Diagonal conjugation is its own inverse. -/
theorem undo_signs (s : Fin d → ℤˣ)
    (he : matrix h = signDiagonal m s * matrix g * signDiagonal m s) :
    matrix g = signDiagonal m s * matrix h * signDiagonal m s := by
  rw [he, ← mul_assoc, ← mul_assoc, signDiagonal_mul_self, one_mul, mul_assoc,
    signDiagonal_mul_self, mul_one]

private theorem signs_product (s t : Fin d → ℤˣ) :
    signDiagonal m s * signDiagonal m t = signDiagonal m (s*t) := by
  simp only [signDiagonal, Matrix.diagonal_mul_diagonal, Pi.mul_apply,
    Finset.prod_mul_distrib, Units.val_mul, Int.cast_mul]

theorem signed_inv (s : Fin d → ℤˣ)
    (he : matrix h = signDiagonal m s * matrix g * signDiagonal m s) :
    matrix h⁻¹ = signDiagonal m s * matrix g⁻¹ * signDiagonal m s := by
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := m) s
  rw [show h = φ g from matrix_injective (he.trans (hφ g).symm), ← map_inv, hφ]

private theorem reversed_signs (s : Fin d → ℤˣ) (i j : Fin (d+1)) (hij : i < j) :
    let a : Root d := ⟨(i,j),hij⟩
    let b : Root d := ⟨(j.rev,i.rev),by simpa using hij⟩
    a.signMultiplier (s ∘ Fin.rev) = b.signMultiplier s := by
  dsimp only [Root.signMultiplier]
  apply Finset.prod_bij (fun i _ => i.rev)
  · intro x hx
    simp only [Root.colors, Finset.mem_filter, Finset.mem_univ, true_and,
      Root.row, Root.col, Fin.val_rev] at hx ⊢
    omega
  · intro a _ b _ he
    exact Fin.rev_inj.mp he
  · intro y hy
    refine ⟨y.rev,?_,Fin.rev_rev y⟩
    simp only [Root.colors, Finset.mem_filter, Finset.mem_univ, true_and,
      Root.row, Root.col, Fin.val_rev] at hy ⊢
    omega
  · intros; rfl

theorem signed_reflect (s : Fin d → ℤˣ)
    (he : matrix h = signDiagonal m s * matrix g * signDiagonal m s)
    (hf : matrix y = reflect (matrix h)) (hz : matrix z = reflect (matrix g)) :
    matrix y = signDiagonal m (s ∘ Fin.rev) * matrix z * signDiagonal m (s ∘ Fin.rev) := by
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := m) (s ∘ Fin.rev)
  rw [← hφ]
  congr 1
  apply ext_upper
  intro i j hij
  rw [hf, hφ, hz, he]
  let a : Root d := ⟨(i,j),hij⟩
  let b : Root d := ⟨(j.rev,i.rev),by simpa using hij⟩
  change (signDiagonal m s * matrix g * signDiagonal m s) b.row b.col =
    (signDiagonal m (s ∘ Fin.rev) * reflect (matrix g) * signDiagonal m (s ∘ Fin.rev)) a.row a.col
  rw [signDiagonal_entry _ _ b, signDiagonal_entry _ _ a,
    show a.signMultiplier (s ∘ Fin.rev) = b.signMultiplier s from reversed_signs s i j hij]
  rfl

theorem Represents.of_signs (hr : Represents h z) (s : Fin d → ℤˣ)
    (he : matrix h = signDiagonal m s * matrix g * signDiagonal m s) :
    Represents g z := by
  obtain ⟨y,t,ho,ht⟩ := hr
  have finish (x : Unitriangular d m) (u : Fin d → ℤˣ) (hx : Orientation g x)
      (hs : matrix y = signDiagonal m u * matrix x * signDiagonal m u) : Represents g z := by
    refine ⟨x,t*u,hx,?_⟩
    rw [ht, hs, ← mul_assoc, ← mul_assoc, signs_product, mul_assoc, signs_product,
      mul_comm u t]
  have refl (b : Unitriangular d m) : ∃ c, matrix c = reflect (matrix b) := by
    obtain ⟨w,rfl,_⟩ := shortest_word b
    exact ⟨_,reflect_eval w⟩
  rcases ho with rfl|rfl|hf|hf
  · exact finish g s (Or.inl rfl) he
  · exact finish g⁻¹ s (Or.inr (Or.inl rfl)) (signed_inv s he)
  · obtain ⟨c,hc⟩ := refl g
    exact finish c _ (Or.inr (Or.inr (Or.inl hc))) (signed_reflect s he hf hc)
  · obtain ⟨c,hc⟩ := refl g⁻¹
    exact finish c _ (Or.inr (Or.inr (Or.inr hc))) (signed_reflect s (signed_inv s he) hf hc)

end UnitriangularModularDiameter.Exact
