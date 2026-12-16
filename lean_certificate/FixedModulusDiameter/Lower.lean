module

public import FixedModulusDiameter.Target
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! # The word length of the antidiagonal targets -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Pivots

set_option autoImplicit false

variable {d m p : ℕ}

private theorem sample_exists (a : ZMod m) :
    ∃ g : Unitriangular d m, matrix g = sample a := by
  let A : SquareMatrix d m := sample a
  have ht : A.IsUpperTriangular := by
    intro i j h
    change j < i at h
    exact (sample_entry a h.le).trans (Matrix.one_apply_ne h.ne.symm)
  have hd (i) : A i i = 1 := (sample_entry a le_rfl).trans (Matrix.one_apply_eq _)
  have hu : IsUnit A.det := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  let g := Matrix.GeneralLinearGroup.mk'' A hu
  exact ⟨⟨g, (mem_unitriangularSubgroup_iff g).mpr ⟨ht,hd⟩⟩, rfl⟩

private theorem word_step (f : ZMod m →+* ZMod p) (i : Fin d) (ε : ℤˣ) (w : Word d) :
    (matrix (Word.eval ((i,ε)::w) m)).map f =
      Matrix.transvection i.castSucc i.succ ((ε : ℤ) : ZMod p) *
        (matrix (w.eval m)).map f := by
  let r : Root d := ⟨(i.castSucc,i.succ), by simp [Fin.lt_def]⟩
  have h : generator m i ^ (ε : ℤ) = rootElement r ((ε : ℤ) : ZMod m) :=
    (rootElement_one_zpow r (ε : ℤ)).symm
  change (matrix (generator m i ^ (ε : ℤ) * w.eval m)).map f = _
  rw [h]
  change (Matrix.transvection i.castSucc i.succ ((ε : ℤ) : ZMod m) *
    matrix (w.eval m)).map f = _
  rw [Matrix.map_mul]
  congr 1
  ext a b
  simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem word_bound [Fact p.Prime] (f : ZMod m →+* ZMod p) (hd : 3 ≤ d+1)
    (w : Word d) (B : Mat (d+1) (ZMod p)) (π : Fin (d+1) → Fin (d+1))
    (h : Flag ((matrix (w.eval m)).map f) B π) :
    potential ((matrix (w.eval m)).map f) B π ≤ 2*w.length := by
  induction w generalizing B π with
  | nil =>
    have he : (matrix (Word.eval ([] : Word d) m)).map f = 1 := by
      change ((1 : SquareMatrix d m).map f) = _
      ext i j
      simp [Matrix.one_apply, apply_ite]
    rw [he] at h ⊢
    rw [terminal hd h]
    exact Nat.zero_le _
  | cons a w ih =>
    obtain ⟨i,ε⟩ := a
    rw [word_step] at h ⊢
    have he : ((ε : ℤ) : ZMod p) * (ε : ℤ) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    have h' := step h rfl he
    have h₁ := potential_step h rfl he
    have h₂ := ih _ _ h'
    rw [List.length_cons]
    omega

theorem lower [Fact p.Prime] (f : ZMod m →+* ZMod p) (hd : 3 ≤ d+1)
    (a : ZMod m) (ha : f a ≠ 0) :
    (2 * ((d+1).choose 2 + (d+1)/2) +
      marked (sample (f a) : Mat (d+1) (ZMod p)) (eliminate (f a)) target : ℕ) ≤
      2 * diameter d m := by
  obtain ⟨g,hg⟩ := sample_exists (d := d) a
  by_cases hf : diameter d m = ⊤
  · rw [hf, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]
    exact le_top
  obtain ⟨w, hw, hl⟩ := (edist_le_iff_exists_word g (diameter d m).toNat).mp
    (SimpleGraph.edist_le_ediam.trans (ENat.natCast_toNat hf).symm.le)
  have he : (matrix (w.eval m)).map f = sample (f a) := by
    rw [hw,hg]
    ext i j
    simp only [Matrix.map_apply,sample,Matrix.of_apply,Matrix.one_apply]
    split_ifs <;> simp
  have h := word_bound f hd w (eliminate (f a)) target (he.symm ▸ initial ha)
  rw [he,initial_cost hd] at h
  have hh := h.trans (Nat.mul_le_mul_left 2 hl)
  exact (Nat.cast_le (α := ℕ∞)).mpr hh |>.trans_eq (by rw [Nat.cast_mul,
    Nat.cast_ofNat, ENat.natCast_toNat hf])

theorem universal (hd : 3 ≤ d+1) (hm : 2 ≤ m) :
    ((d+1).choose 2 + (d+1)/2 : ℕ) ≤ diameter d m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have h := lower (ZMod.castHom hpm (ZMod p)) hd 1 (by rw [map_one]; exact one_ne_zero)
  have hf : diameter d m = ⊤ ∨ diameter d m ≠ ⊤ := em _
  rcases hf with he | he
  · rw [he]; exact le_top
  rw [← ENat.natCast_toNat he] at h ⊢
  norm_cast at h ⊢
  omega

theorem strengthened (hd : 3 ≤ d+1) (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p ∣ m) :
    ((d+1).choose 2 + (d+1)/2 + d/2 : ℕ) ≤ diameter d m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
    fun h => (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h)).not_gt hkp
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  have h1 : (2 : ZMod p) ≠ 1 := by
    intro he
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination he)
  have hm : (2 : ZMod p) ≠ -1 := by
    intro he
    exact h3 (by linear_combination he)
  have h := lower (ZMod.castHom hpm (ZMod p)) hd 2 (by rw [map_ofNat]; exact h2)
  rw [map_ofNat, initial_marks h2 h1 hm] at h
  by_cases he : diameter d m = ⊤
  · rw [he]; exact le_top
  rw [← ENat.natCast_toNat he] at h ⊢
  norm_cast at h ⊢
  omega

end UnitriangularModularDiameter.FixedModulus.Pivots
