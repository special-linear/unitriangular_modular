module

public import ExactDiameters.Exclusions.FirstSigns
public import ExactDiameters.Exclusions.ColumnSearch
public import ExactDiameters.Coordinates

/-! # Searching with fixed first signs and two distance estimates

The packed representation and its two updates may depend on the dimension.
The same proof works with any two lower bounds on the residual distance.
At a node the inverse is updated on the right, with the opposite sign. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.NormalizedSearch

open FixedModulus FixedModulus.Binary Shortlex
open ColumnSearch (R G residue)

set_option autoImplicit false

/-- A diagonal sign change may only negate entries of additive order
dividing two. All other nonzero entries must retain their sign. -/
theorem fixed_of_signs {d m : ℕ} {g : Unitriangular d m} (s : Fin d → ℤˣ)
    (h : ∀ i j (hij : i < j), Root.signMultiplier (⟨(i,j),hij⟩ : Root d) s = 1 ∨
      -matrix g i j = matrix g i j) :
    signDiagonal m s * matrix g * signDiagonal m s = matrix g := by
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := m) s
  rw [← hφ]
  congr 1
  apply ext_upper
  intro i j hij
  rw [hφ]
  let r : Root d := ⟨(i,j),hij⟩
  change (_ * matrix g * _) r.row r.col = matrix g r.row r.col
  rw [signDiagonal_entry]
  rcases Int.units_eq_one_or (r.signMultiplier s) with ht | ht
  · simp [ht]
  · have he := (h i j hij).resolve_left (show r.signMultiplier s ≠ 1 by rw [ht]; decide)
    simpa [ht] using he

/-- A concrete implementation supplies the residual encoding, both
updates, and the distance bounds used to prune a branch. -/
structure Engine (d m : ℕ) (E : Type) where
  pack : G d m → E
  left : E → R m → Fin d → E
  right : E → R m → Fin d → E
  left_pack : ∀ g i t, left (pack g) (residue t) i = pack (X i (t : ℤ) * g)
  right_pack : ∀ g i t, right (pack g) (residue t) i = pack (g * X i (t : ℤ))
  p : E → ℕ
  q : E → ℕ
  lower : ∀ g, p (pack g) ≤ wordLength g
  other : ∀ g, q (pack g) ≤ wordLength g
  nonzero : E → Bool
  start : nonzero (pack 1) = false
  check : ℕ → ℕ → ℕ → ℕ → R m → E → E → Bool
  zero : ∀ mask used last prev, check 0 mask used last prev (pack 1) (pack 1) = false
  step : ∀ k mask used last prev b c,
    check (k+1) mask used last prev b c =
      (decide (k+1 < p b) || decide (k+1 < p c) || decide (k+1 < q b) || decide (k+1 < q c) ||
        (nonzero b && (List.finRange d).all fun i =>
          mask.testBit i.val || [(1:R m),-1].all fun s =>
            (last == i.val && prev != s) || (s != 1 && !used.testBit i.val) ||
              check k (forbid mask i.val) (used ||| 2^i.val) i.val s (left b (-s) i) (right c s i)))

variable {d m : ℕ} {E : Type}

private theorem unit_sign (t : ℤˣ) : residue (m := m) t = 1 ∨ residue (m := m) t = -1 := by
  change ((t : ℤ) : ZMod (m+1)) = 1 ∨ ((t : ℤ) : ZMod (m+1)) = -1
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp

private theorem survives (e : Engine d m E)
    (w : Word d) (k mask used last : ℕ) (prev : ℤˣ)
    (had : Admissible (m+1) w) (hm : Avoids (m+1) w mask) (hr : Reduced w last prev)
    (hnorm : Normalized used w) (hl : w.length ≤ k) :
    e.check k mask used last (if last = d then 0 else residue (m := m) prev)
      (e.pack (w.eval (m+1))) (e.pack (w.eval (m+1))⁻¹) = false := by
  induction w generalizing k mask used last prev with
  | nil =>
    have h0 := (wordLength_le_iff (1 : Unitriangular d (m+1)) 0).mpr ⟨[], rfl, le_rfl⟩
    have hz := Nat.eq_zero_of_le_zero ((e.lower 1).trans h0)
    have hr := Nat.eq_zero_of_le_zero ((e.other 1).trans h0)
    change e.check _ _ _ _ _ (e.pack 1) (e.pack (1 : Unitriangular d (m+1))⁻¹) = false
    rw [inv_one]
    cases k with
    | zero => exact e.zero ..
    | succ k => rw [e.step, hz, hr, e.start]; simp
  | cons l w ih =>
    obtain ⟨i,t⟩ := l
    cases k with
    | zero => simp at hl
    | succ k =>
      let g := Word.eval ((i,t)::w) (m+1)
      have hg : wordLength g ≤ k+1 := (length_le_of_eval (w := (i,t)::w) rfl).trans hl
      have hgi : wordLength g⁻¹ ≤ k+1 := by rw [length_inv]; exact hg
      have hm' : mask.testBit i.val = false := Bool.eq_false_iff.mpr fun h => hm i t w h rfl rfl
      have ht : residue (m := m) t ∈ [1, -1] := by simp [unit_sign t]
      have hprev : ¬ (last = i.val ∧
          (if last = d then 0 else residue (m := m) prev) ≠ residue t) := by
          rintro ⟨he,hne⟩
          apply hne
          rw [ite_eq_right (by omega : last ≠ d), hr i t w rfl he]
      have hleft : e.left (e.pack g) (-residue (m := m) t) i = e.pack (Word.eval w (m+1)) := by
        have hn : -residue (m := m) t = residue (m := m) (-t) := by
          exact (Int.cast_neg (R := ZMod (m+1)) (t : ℤ)).symm
        rw [hn, e.left_pack]
        change e.pack (X i ((↑(-t)) : ℤ) * (X i (t : ℤ) * Word.eval w (m+1))) = _
        simp [X]
      have hright : e.right (e.pack g⁻¹) (residue (m := m) t) i = e.pack (Word.eval w (m+1))⁻¹ := by
        rw [e.right_pack]
        change e.pack ((X i (t : ℤ) * Word.eval w (m+1))⁻¹ * X i (t : ℤ)) = _
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      apply Bool.eq_false_iff.mpr
      intro hc
      rw [e.step] at hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rcases hc with (((cut|cut)|cut)|cut)|cut
      · exact (not_lt_of_ge ((e.lower g).trans hg)) cut
      · exact (not_lt_of_ge ((e.lower g⁻¹).trans hgi)) cut
      · exact (not_lt_of_ge ((e.other g).trans hg)) cut
      · exact (not_lt_of_ge ((e.other g⁻¹).trans hgi)) cut
      obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp cut
      have hi := List.all_eq_true.mp h i (List.mem_finRange _)
      rw [hm', Bool.false_or] at hi
      have hh := List.all_eq_true.mp hi _ ht
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
        Bool.not_eq_true'] at hh
      have hn := hh.resolve_left (by
        rintro (hbad | ⟨hs,hu⟩)
        · exact hprev hbad
        · apply hs
          rw [hnorm.1 hu]
          exact Int.cast_one (R := ZMod (m+1)))
      rw [hleft, hright] at hn
      have hs := ih k (forbid mask i.val) (used ||| 2^i.val) i.val t
        (Admissible.append (u := [(i,t)]) (v := w) had).2 (mask_tail had hm)
        (reduced_tail had) hnorm.2 (by simpa using hl)
      rw [ite_eq_right i.isLt.ne] at hs
      rw [hs] at hn
      contradiction

theorem excludes (e : Engine d m E) (initial : ℕ) {g : G d m} {k : ℕ}
    (fixes : ∀ s : Fin d → ℤˣ, (∀ i, initial.testBit i.val = true → s i = 1) →
      signDiagonal (m+1) s * matrix g * signDiagonal (m+1) s = matrix g)
    (hc : e.check k 0 initial d 0 (e.pack g) (e.pack g⁻¹) = true) : Excludes g k := by
  apply suffices_normalized initial fixes
  intro w hw had hn hl
  have hr : Reduced w d 1 := by intro i _ _ _ he; omega
  have hs := survives e w k 0 initial d 1 had (by simp [Avoids]) hr hn hl
  rw [hw, ite_eq_left rfl, hc] at hs
  contradiction

end UnitriangularModularDiameter.Exact.NormalizedSearch
