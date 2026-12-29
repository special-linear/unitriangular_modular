module

public import ExactDiameters.Exclusions.Shortlex

/-! # Excluding short words by distances in projections

Two functions give lower bounds for the same matrix. Apply them also to
its inverse. A signed row operation on the matrix updates only one column
of its inverse. Neither lower bound needs to be exact. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ColumnSearch

open FixedModulus FixedModulus.Binary Shortlex

set_option autoImplicit false

abbrev R (m : ℕ) := Fin (m+1)
abbrev G (d m : ℕ) := Unitriangular d (m+1)
abbrev Mat (d m : ℕ) := Vector (Vector (R m) (d+1)) (d+1)
abbrev Search (d m : ℕ) := ℕ → ℕ → ℕ → R m → Mat d m → Mat d m → Bool

variable {d m : ℕ}

def left (b : Mat d m) (i : Fin d) (s : R m) : Mat d m :=
  b.set i.val (Vector.ofFn fun j => b[i.val][j.val] + s * b[i.val+1][j.val])

def right (b : Mat d m) (i : Fin d) (s : R m) : Mat d m :=
  Vector.ofFn fun j => b[j.val].set (i.val+1) (b[j.val][i.val+1] + s * b[j.val][i.val])

def residue (t : ℤˣ) : R m := ((t : ℤ) : ZMod (m+1))

private theorem unit_sign (t : ℤˣ) : residue (m := m) t = 1 ∨ residue (m := m) t = -1 := by
  change ((t : ℤ) : ZMod (m+1)) = 1 ∨ ((t : ℤ) : ZMod (m+1)) = -1
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp

def value (g : G d m) (i j : Fin (d+1)) : R m := matrix g i j

def pack (g : G d m) : Mat d m :=
  Vector.ofFn fun i => Vector.ofFn fun j => value g i j

private theorem left_pack (g : G d m) (i : Fin d) (t : ℤˣ) :
    left (pack g) i (residue t) = pack (X i (t : ℤ) * g) := by
  apply Vector.ext
  intro r hr
  apply Vector.ext
  intro j hj
  rw [left, Vector.getElem_set]
  split
  · rename_i h
    subst r
    simp only [pack, Vector.getElem_ofFn]
    simp only [value, row_update]
    rw [ite_eq_left (show (⟨i.val, _⟩ : Fin (d+1)) = i.castSucc by rfl)]
    rfl
  · rename_i h
    simp only [pack, Vector.getElem_ofFn]
    simp only [value, row_update]
    rw [ite_eq_right (show (⟨r, hr⟩ : Fin (d+1)) ≠ i.castSucc from
      fun e => h (congrArg Fin.val e).symm), add_zero]

private theorem right_pack (g : G d m) (i : Fin d) (t : ℤˣ) :
    right (pack g) i (residue t) = pack (g * X i (t : ℤ)) := by
  apply Vector.ext
  intro r hr
  apply Vector.ext
  intro j hj
  simp only [right, Vector.getElem_ofFn, Vector.getElem_set, pack]
  split
  · rename_i h
    subst j
    exact (col g i (t : ℤ) ⟨r,hr⟩).symm
  · rename_i h
    exact (other g i (t : ℤ) ⟨r,hr⟩ ⟨j,hj⟩ (fun e => h (congrArg Fin.val e).symm)).symm

def identity (d m : ℕ) : Mat d m :=
  Vector.ofFn fun i => Vector.ofFn fun j => if i = j then 1 else 0

theorem pack_one : pack (1 : G d m) = identity d m := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
  simp only [identity, pack, Vector.getElem_ofFn]
  change (1 : SquareMatrix d (m+1)) ⟨i,hi⟩ ⟨j,hj⟩ = _
  rw [Matrix.one_apply]
  split <;> rfl

/-- At zero budget even a partial identity test is sufficient. For a
positive budget, preserve all legal branches unless a projection cuts
the branch off. -/
structure Rules (f : Search d m) (p q : Mat d m → ℕ) : Prop where
  lower : ∀ g, p (pack g) ≤ wordLength g
  other : ∀ g, q (pack g) ≤ wordLength g
  zero : ∀ mask last prev, f 0 mask last prev (identity d m) (identity d m) = false
  step : ∀ k mask last prev b c,
    f (k+1) mask last prev b c =
      (decide (k+1 < p b) || decide (k+1 < p c) || decide (k+1 < q b) || decide (k+1 < q c) ||
        ((b != identity d m) &&
        (List.finRange d).all fun i =>
          mask.testBit i.val || [(1:R m),-1].all fun s =>
            (last == i.val && prev != s) ||
              f k (forbid mask i.val) i.val s (left b i (-s)) (right c i s)))

variable {f : Search d m} {p q : Mat d m → ℕ}

private theorem survives (h : Rules f p q)
    (w : Word d) (k mask last : ℕ) (prev : ℤˣ)
    (had : Admissible (m+1) w) (hm : Avoids (m+1) w mask) (hr : Reduced w last prev)
    (hl : w.length ≤ k) :
    f k mask last (if last = d then 0 else residue prev)
      (pack (w.eval (m+1))) (pack (w.eval (m+1))⁻¹) = false := by
  induction w generalizing k mask last prev with
  | nil =>
    have h0 := (wordLength_le_iff (1 : G d m) 0).mpr ⟨[], rfl, le_rfl⟩
    have hp := h.lower 1
    have hq := h.other 1
    change f _ _ _ _ (pack 1) (pack (1 : G d m)⁻¹) = false
    rw [inv_one]
    cases k with
    | zero => rw [pack_one, h.zero]
    | succ k =>
      have ep : p (pack 1) = 0 := by omega
      have eq : q (pack 1) = 0 := by omega
      rw [h.step, ep, eq, pack_one]
      simp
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
      have hprev : ¬ (last = i.val ∧ (if last = d then 0 else residue (m := m) prev) ≠ residue t) :=
        by
          rintro ⟨he,hne⟩
          apply hne
          rw [ite_eq_right (by omega : last ≠ d), hr i t w rfl he]
      have hleft : left (pack g) i (-residue t) = pack (Word.eval w (m+1)) := by
        have hn : -residue (m := m) t = residue (-t) := by
          exact (Int.cast_neg (R := ZMod (m+1)) (t : ℤ)).symm
        rw [hn, left_pack]
        change pack (X i ((↑(-t)) : ℤ) * (X i (t : ℤ) * Word.eval w (m+1))) = _
        simp [X]
      have hright : right (pack g⁻¹) i (residue t) = pack (Word.eval w (m+1))⁻¹ := by
        rw [right_pack]
        change pack ((X i (t : ℤ) * Word.eval w (m+1))⁻¹ * X i (t : ℤ)) = _
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      apply Bool.eq_false_iff.mpr
      intro hc
      rw [h.step] at hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      rcases hc with (((cut|cut)|cut)|cut)|cut
      · exact (not_lt_of_ge ((h.lower g).trans hg)) cut
      · exact (not_lt_of_ge ((h.lower g⁻¹).trans hgi)) cut
      · exact (not_lt_of_ge ((h.other g).trans hg)) cut
      · exact (not_lt_of_ge ((h.other g⁻¹).trans hgi)) cut
      obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp cut
      have hi := List.all_eq_true.mp h i (List.mem_finRange _)
      rw [hm', Bool.false_or] at hi
      have hh := List.all_eq_true.mp hi _ ht
      rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hh
      have hn := hh.resolve_left hprev
      rw [hleft, hright] at hn
      have hs := ih k (forbid mask i.val) i.val t
        (Admissible.append (u := [(i,t)]) (v := w) had).2 (mask_tail had hm)
        (reduced_tail had) (by simpa using hl)
      rw [ite_eq_right i.isLt.ne] at hs
      rw [hs] at hn
      contradiction

theorem excludes (h : Rules f p q) {g : G d m} {b c : Mat d m} {k : ℕ}
    (hg : pack g = b) (hi : pack g⁻¹ = c) (hc : f k 0 d 0 b c = true) : Excludes g k := by
  apply suffices_admissible
  intro w hw had hl
  have hr : Reduced w d 1 := by intro i _ _ _ he; omega
  have hs := survives h w k 0 d 1 had (by simp [Avoids]) hr hl
  rw [hw, hg, hi, ite_eq_left rfl, hc] at hs
  contradiction

end UnitriangularModularDiameter.Exact.ColumnSearch
