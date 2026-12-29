module

public import ExactDiameters.Binary.WindowTransfer
public import ExactDiameters.Binary.WindowKey

/-! # Soundness of reductions, neighbors and the exceptional orbit -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

variable {a : ByteArray} {b depth budget : ℕ} {x : W} {g : Key}

theorem test9_sound (ha : labels a = true) (h : test9 a x budget = true) :
    size9 x ≤ budget := by
  simp only [test9, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h|h)|(h|h)
  · exact (bound9_sound ha _).trans h
  · rw [← size9_flip]; exact (bound9_sound ha _).trans h
  · rw [← size9_inverse]; exact (bound9_sound ha _).trans h
  · rw [← size9_inverse, ← size9_flip]; exact (bound9_sound ha _).trans h

theorem solves9_sound (ha : labels a = true) (h : solves9 a x budget depth = true) :
    size9 x ≤ budget := by
  induction depth generalizing x budget with
  | zero => exact test9_sound ha h
  | succ depth ih =>
    rw [solves9, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    rcases h with h | ⟨hb,h | h⟩
    · exact test9_sound ha h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := short_move9 x i
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := short_move9 (flip x) i
      rw [← size9_flip]
      omega

theorem strip_sound (ha : labels a = true) (h : strip a g budget depth = true) :
    len g ≤ budget := by
  apply (reduction g).trans
  simp only [strip, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h|⟨hc,h⟩
  · exact (Nat.add_le_add_right (limit9 _) _).trans h
  have := solves9_sound ha h
  omega

theorem test_sound (ha : labels a = true) (h : test a g budget depth = true) :
    len g ≤ budget := by
  simp only [test, Bool.or_eq_true] at h
  rcases h with (h|h)|(h|h)
  · exact strip_sound ha h
  · rw [← len_mirror]; exact strip_sound ha h
  · rw [← len_inverse]; exact strip_sound ha h
  · rw [← len_inverse, ← len_mirror]; exact strip_sound ha h

theorem solves_sound (ha : labels a = true) (h : solves a g budget depth = true) :
    len g ≤ budget := by
  induction depth generalizing g budget with
  | zero => exact test_sound ha h
  | succ depth ih =>
    rw [solves, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    rcases h with h | ⟨hb,h | h⟩
    · exact test_sound ha h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := short_move g i
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := short_move (mirror g) i
      rw [← len_mirror]
      omega

def Named (g : Key) := Represents (decode g) (ofKey 9 2 6683514372184)

theorem named_mirror (h : Named (mirror g)) : Named g :=
  Represents.of_reflect h (decode_mirror g)

theorem named_inverse (h : Named (inverse g)) : Named g := by
  apply Represents.of_inv
  rwa [Named, decode_inverse] at h

theorem named_same (h : same (read 6683514372184) g = true) : Named g := by
  rw [Named, ← key_congr h, named_key]
  refine ⟨_,1,Or.inl rfl,?_⟩
  have ht : signDiagonal 2 (1 : Fin 9 → ℤˣ) = 1 := by
    ext i j
    simp [signDiagonal,Matrix.diagonal_apply,Matrix.one_apply]
  rw [ht, one_mul, mul_one]

theorem matches_sound (h : matchesKey 6683514372184 g = true) : Named g := by
  simp only [matchesKey, Bool.or_eq_true] at h
  rcases h with (h|h)|(h|h)
  · exact named_same h
  · exact named_mirror (named_same h)
  · exact named_inverse (named_same h)
  · exact named_inverse (named_mirror (named_same h))

theorem finish_sound (ha : labels a = true) (h : finish a g = true) (hg : 54 ≤ len g) :
    Named g := by
  simp only [finish, Bool.or_eq_true] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · have := test_sound ha h; omega
  · have := test_sound ha h; omega
  · have := solves_sound ha h; omega
  · exact matches_sound h
  · have := solves_sound ha h; omega
  · have := solves_sound ha h; omega

end UnitriangularModularDiameter.Exact.DoubleSweep
