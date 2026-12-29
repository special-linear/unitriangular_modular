module

public import ExactDiameters.Frames.Reduction.FrameLifted
public import FrameCluster

/-! # Sign choices on a smaller residual -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q : ℕ} {E : Type} {o : Ops k q E} (M : Model o)

private theorem signs_product (s t : Fin (k+1) → ℤˣ) :
    signDiagonal (q+1) s * signDiagonal (q+1) t = signDiagonal (q+1) (s*t) := by
  simp only [signDiagonal, Matrix.diagonal_mul_diagonal, Pi.mul_apply,
    Finset.prod_mul_distrib, Units.val_mul, Int.cast_mul]

include M

theorem flip_twice {i : ℕ} (hi : i < signs k) (b : E) :
    o.flip i (o.flip i b) = b := by
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  apply matrix_injective
  rw [M.conjugate i hi]
  exact (undo_signs _ (M.conjugate i hi b)).symm

theorem flip_pair (hc : AllSigns M) {i j : ℕ} (hi : i < signs k) (hj : j < signs k) (b : E) :
    ∃ t < signs k, o.flip t (o.flip j b) = o.flip i b := by
  obtain ⟨t,ht,he⟩ := hc (M.colors i * M.colors j)
  refine ⟨t,ht,?_⟩
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  apply matrix_injective
  have hb := undo_signs _ (M.conjugate j hj b)
  rw [M.conjugate t ht, M.conjugate i hi b, hb]
  conv =>
    lhs
    lhs
    lhs
    rw [he, ← signs_product]
  conv =>
    lhs
    rhs
    rw [he, mul_comm, ← signs_product]
  simp only [mul_assoc]

theorem flip_inv {i : ℕ} (hi : i < signs k) (b : E) :
    o.inv (o.flip i b) = o.flip i (o.inv b) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  apply matrix_injective
  rw [M.conjugate i hi (o.inv b), M.inverse, M.inverse]
  exact signed_inv _ (M.conjugate i hi b)

theorem flip_mul {i : ℕ} (hi : i < signs k) (a b : E) :
    o.mul (o.flip i a) (o.flip i b) = o.flip i (o.mul a b) := by
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := q+1) (M.colors i)
  have he (v : E) : M.decode (o.flip i v) = φ (M.decode v) :=
    matrix_injective ((M.conjugate i hi _).trans (hφ _).symm)
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  rw [M.product, he, he, he, M.product, map_mul]

theorem flip_mirror (hc : AllSigns M) {i : ℕ} (hi : i < signs k) (b : E) :
    ∃ j < signs k, o.mirror (o.flip i b) = o.flip j (o.mirror b) := by
  obtain ⟨j,hj,he⟩ := hc (M.colors i ∘ Fin.rev)
  refine ⟨j,hj,?_⟩
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  apply matrix_injective
  rw [M.conjugate j hj,he]
  exact signed_reflect _ (M.conjugate i hi b) (M.reflection _) (M.reflection _)

theorem restore_of_test (hc : AllSigns M) {b : E} {f ok : E → Bool}
    (h : ∀ a, ok a = true → ∀ i < signs k, f (o.flip i a) = true)
    (ht : test o ok b = true) : restore o f b = true := by
  simp only [test,Bool.and_eq_true] at ht
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨j,hj,hj'⟩ := flip_mirror M hc hi b
  obtain ⟨l,hl,hl'⟩ := flip_mirror M hc hi (o.inv b)
  simp only [Bool.and_eq_true,flip_inv M hi,hj',hl']
  exact ⟨⟨h _ ht.1.1 i hi,h _ ht.1.2 j hj⟩,h _ ht.2.1 i hi,h _ ht.2.2 l hl⟩

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
