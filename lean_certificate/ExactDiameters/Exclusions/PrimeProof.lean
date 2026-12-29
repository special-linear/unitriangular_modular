module

public import ExactDiameters.Exclusions.BinaryProof
public import PrimeFlagSearch
public import FixedModulusDiameter.Target

/-! # Soundness of signed pivot search

Besides the inversion number, each untouched pair of cuts reserves a forced
stationary move. The central cut in even dimension costs two. Each pivot
outside the two sign classes contributes another half unit. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.PrimeFlag

open Shortlex BinaryFlag FixedModulus FixedModulus.Pivots FixedModulus.Binary

set_option autoImplicit false

variable {n d m : ℕ} [Fact (m+1).Prime]

/-- View the residues stored by the search in the coefficient field. -/
def val (r : R m) : ZMod (m+1) := r

def basis (b : Basis n m) : Mat n (ZMod (m+1)) := Matrix.of fun i j => val b[i.val][j.val]

def Valid (inv : Table m) : Prop := ∀ r : R m, val inv[r.val] = (val r)⁻¹

variable (b : Basis n m) (p : Pivots n) (x y : Fin n) (e : R m)

private theorem test :
    Exchanges (basis b) (pivot p) x y (val e) ↔ exchange p x y (factor b x y e) = true := by
  simp only [exchange, Bool.or_eq_true, beq_iff_eq, rises, decide_eq_true_eq]
  rfl

private theorem changes {inv : Table m} (hv : Valid inv) :
    let z := factor b x y e
    basis (advance b x y e z inv[z.val] (exchange p x y z)) =
      update (basis b) (pivot p) x y (val e) := by
  intro z
  unfold Valid at hv
  ext i j
  rw [update_apply]
  simp only [test]
  have h (u : Fin n) :
      val ((b[u.val].set y.val (b[u.val][y.val] + e * b[u.val][x.val]))[j.val]) =
        if j = y then basis b u y + val e * basis b u x else basis b u j := by
    rw [Vector.getElem_set]
    split_ifs <;> first | rfl | omega
  have hz : val z = delta (basis b) x y (val e) := rfl
  have hm (r s : R m) : val (r * s) = val r * val s := rfl
  have hs (r s : R m) : val (r - s) = val r - val s := rfl
  change val ((advance _ _ _ _ _ _ _)[i.val][j.val]) = _
  unfold advance
  simp only [Vector.getElem_ofFn, Fin.eta]
  split_ifs <;> simp only [Vector.getElem_ofFn, hs, hm, hv, hz, h]

def Tracks (A : Mat n (ZMod (m+1))) (b : Basis n m) (p : Pivots n) (a : Coeff n m) :=
  ∀ i : Fin n, val a[i.val] = (basis b * A) i (pivot p i)

private theorem tracks_step {A : Mat n (ZMod (m+1))} {a : Coeff n m}
    {inv : Table m} (hv : Valid inv) (adj : x.val + 1 = y.val)
    (hf : Flag (Matrix.transvection x y (val e) * A) (basis b) (pivot p))
    (ht : Tracks (Matrix.transvection x y (val e) * A) b p a) :
    let z := factor b x y e
    let sw := exchange p x y z
    Tracks A (advance b x y e z inv[z.val] sw) (permute p x y sw)
      (coefficients a x y e z inv[z.val] sw) := by
  intro z sw i
  unfold Tracks at ht
  unfold Valid at hv
  rw [changes b p x y e hv, permute_eq p x y (test b p x y e)]
  rw [update, mix_mul, Matrix.mul_assoc, mix_apply, nextPerm]
  have hy : y ≠ x := by omega
  have hz : val z = delta (basis b) x y (val e) := rfl
  have hm (r s : R m) : val (r * s) = val r * val s := rfl
  have hn (r : R m) : val (-r) = -val r := rfl
  by_cases hs : Exchanges (basis b) (pivot p) x y (val e)
  · have hsw : sw = true := (test ..).mp hs
    have hzero : delta (basis b) x y (val e) *
        (basis b * (Matrix.transvection x y (val e) * A)) x (pivot p y) = 0 := by
      rcases hs with hl | h
      · rw [hf.right _ _ hl, mul_zero]
      rw [h, zero_mul]
    by_cases hi : i = x
    · subst i
      simp only [coefficients, Vector.getElem_ofFn, Fin.eta, hsw, hs, ↓reduceIte,
        Function.comp_apply, Equiv.swap_apply_left, hzero, zero_sub, hn, hm, ht]
    by_cases hj : i = y
    · subst i
      simp only [coefficients, Vector.getElem_ofFn, Fin.eta, hsw, hs, hy, ↓reduceIte,
        Function.comp_apply, Equiv.swap_apply_right, hm, ht]
    simp [coefficients, hs, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj, ht]
  · have hsw : sw ≠ true := mt (test ..).mpr hs
    have hl : pivot p y < pivot p x :=
      lt_of_le_of_ne (le_of_not_gt fun h => hs (.inl h)) (hf.inj.ne hy)
    simp only [coefficients, Vector.getElem_ofFn, Fin.eta, hsw, hs, Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i = x
    · subst i
      simp only [↓reduceIte, hm, hz, ht, hf.right _ _ hl, mul_zero, sub_zero]
    by_cases hj : i = y
    · subst i
      simp only [hy, ↓reduceIte, hm, hz, hv, ht]
    simp only [hi, hj, ↓reduceIte, ht]

private theorem marks_eq {A : Mat n (ZMod (m+1))} {a : Coeff n m}
    (ht : Tracks A b p a) : marks a = marked A (basis b) (pivot p) := by
  unfold marks marked
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  have he : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ht i]
  unfold unusual
  have he : a[i.val] = 1 ∨ a[i.val] = -1 ↔ val a[i.val] = 1 ∨ val a[i.val] = -1 := Iff.rfl
  by_cases h : a[i.val] = 1 ∨ a[i.val] = -1
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

/-- Only cuts which are still clean can contribute to the reserve. -/
def Fresh (b : Basis n m) (p : Pivots n) (cs : Cuts n) : Prop :=
  cs.Nodup ∧ ∀ i ∈ cs, Clean (i.val+1) (basis b) (pivot p)

private theorem reserve_le {cs : Cuts n} (hc : Fresh b p cs) :
    reserve n cs ≤ debt (basis b) (pivot p) := by
  unfold reserve debt
  rw [← List.sum_toFinset _ hc.1]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ cs.toFinset))
  apply Finset.sum_le_sum
  intro i hi
  rw [ite_eq_left (hc.2 i (List.mem_toFinset.mp hi))]

private theorem fresh_step {cs : Cuts n} (hc : Fresh b p cs)
    {inv : Table m} (hv : Valid inv) (adj : x.val + 1 = y.val) :
    let z := factor b x y e
    let sw := exchange p x y z
    Fresh (advance b x y e z inv[z.val] sw) (permute p x y sw) (touch y cs) := by
  intro z sw
  refine ⟨hc.1.filter _, ?_⟩
  intro i hi
  obtain ⟨hi, hne⟩ := List.mem_filter.mp hi
  rw [changes b p x y e hv, permute_eq p x y (test b p x y e)]
  exact (hc.2 i hi).preserve adj (by omega) (of_decide_eq_true hne)

private def negative (a : ℤˣ) : Bool := decide (a = -1)

private theorem survives (hd : 3 ≤ d+1) {inv : Table m} (hv : Valid inv)
    (w : Word d) (k mask last : ℕ) (prev : ℤˣ) (cs : Cuts (d+1))
    (b : Basis (d+1) m) (p : Pivots (d+1)) (a : Coeff (d+1) m)
    (hf : Flag (matrix (w.eval (m+1))) (basis b) (pivot p))
    (ht : Tracks (matrix (w.eval (m+1))) b p a) (hc : Fresh b p cs)
    (ha : Admissible (m+1) w) (hm : Avoids (m+1) w mask)
    (hr : Reduced w last prev) (hl : w.length ≤ k) :
    potential (matrix (w.eval (m+1))) (basis b) (pivot p) ≤ 2*w.length ∧
    check (List.finRange d) inv k (invs (pivot p)) mask last (negative prev) cs b p a = false := by
  induction w generalizing k mask last prev cs b p a with
  | nil =>
    change Flag 1 _ _ at hf
    have hz := terminal hd hf
    constructor
    · exact hz.le
    have hm' := marks_eq b p ht
    have hc' := reserve_le b p hc
    change Tracks 1 _ _ _ at ht
    change marks a = marked 1 _ _ at hm'
    unfold potential at hz
    have h0 : invs (pivot p) = 0 := by omega
    have h1 : reserve (d+1) cs = 0 := by omega
    have h2 : marks a = 0 := by omega
    cases k <;> simp [h0, h1, h2, check]
  | cons l w ih =>
    obtain ⟨j,t⟩ := l
    cases k with
    | zero => simp at hl
    | succ k =>
      let x := j.castSucc
      let y := j.succ
      let e : R m := sign (negative t)
      let z := factor b x y e
      let sw := exchange p x y z
      have et : ((t : ℤ) : ZMod (m+1)) = val e := by
        change ((t : ℤ) : ZMod (m+1)) = val (sign (negative t))
        rcases Int.units_eq_one_or t with rfl | rfl
        · rw [Units.val_one, Int.cast_one]; rfl
        · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; rfl
      have ee : val e * val e = 1 := by
        rw [← et]; rcases Int.units_eq_one_or t with rfl | rfl <;> simp
      have hx : matrix (Word.eval ((j,t)::w) (m+1)) =
          Matrix.transvection x y (val e) * matrix (Word.eval w (m+1)) := by
        change matrix (X (m := m+1) j (t : ℤ)) * matrix (Word.eval w (m+1)) = _
        rw [matrix_letter, et]
      rw [hx] at hf ht ⊢
      have hf' : Flag (matrix (Word.eval w (m+1)))
          (basis (advance b x y e z inv[z.val] sw)) (pivot (permute p x y sw)) := by
        rw [changes b p x y e hv, permute_eq p x y (test b p x y e)]
        exact step hf rfl ee
      have ha' := (Admissible.append (u := [(j,t)]) (v := w) ha).2
      have hnext := ih k (forbid mask j.val) _ _ _ _ _ _ hf' (tracks_step b p x y e hv rfl hf ht)
        (fresh_step b p x y e hc hv rfl) ha' (mask_tail ha hm) (reduced_tail ha)
        (by simpa using hl)
      obtain ⟨hp, hn⟩ := hnext
      have hi : invs (pivot (permute p x y sw)) ≤ k := by
        unfold potential at hp
        simp only [List.length_cons] at hl
        omega
      rw [count_eq p x y (test b p x y e) rfl hf.inj] at hi hn
      rw [changes b p x y e hv, permute_eq p x y (test b p x y e)] at hp
      have hbound := le_trans (potential_step hf rfl ee) (Nat.add_le_add_right hp 2)
      rw [List.length_cons]
      refine ⟨by omega, ?_⟩
      have hmask : mask.testBit j.val = false := by
        exact Bool.eq_false_iff.mpr fun hj => hm j t w hj rfl rfl
      have hskip : ¬ (last = j.val ∧ negative prev ≠ negative t) :=
        fun h => h.2 (congrArg negative (hr j t w rfl h.1))
      apply Bool.eq_false_iff.mpr
      intro h
      rw [check, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true] at h
      rcases h with h | ⟨_,h⟩
      · rw [marks_eq b p ht] at h
        have := reserve_le b p hc
        unfold potential at hbound
        simp only [List.length_cons] at hl
        omega
      have hj := h j (List.mem_finRange j)
      rw [hmask, Bool.false_or, List.all_eq_true] at hj
      have hs := hj (negative t) (by cases negative t <;> simp)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
        decide_eq_true_eq] at hs
      exact hs.elim hskip (fun h => h.elim (not_lt_of_ge hi) (by rw [hn]; decide))

/-- The antidiagonal pivot basis starts with all its cut pairs untouched. -/
theorem fresh_initial (r : ZMod (m+1)) (hb : basis b = eliminate r)
    (hp : pivot p = target) : Fresh b p (List.finRange (n/2)) := by
  refine ⟨List.nodup_finRange _, ?_⟩
  intro i _
  rw [hb, hp]
  exact initial_clean _ _ (by omega)

/-- A successful signed search excludes every word within the budget. -/
theorem excludes {g : Unitriangular d (m+1)} {k s : ℕ} (hd : 3 ≤ d + 1)
    (inv : Table m) (hv : Valid inv) (b : Basis (d+1) m) (p : Pivots (d+1))
    (a : Coeff (d+1) m) (cs : Cuts (d+1))
    (hf : Flag (matrix g) (basis b) (pivot p)) (ht : Tracks (matrix g) b p a)
    (hc : Fresh b p cs) (hs : invs (pivot p) = s)
    (ok : check (List.finRange d) inv k s 0 d false cs b p a = true) : Excludes g k := by
  apply suffices_admissible
  intro w hw ha hl
  rw [← hw] at hf ht
  have hr : Reduced w d 1 := by intro i _ _ _ he; omega
  have h := (survives hd hv w k 0 d 1 cs b p a hf ht hc ha (by simp [Avoids])
    hr hl).2
  change check _ _ _ _ _ _ false _ _ _ _ = false at h
  rw [hs, ok] at h
  contradiction

end UnitriangularModularDiameter.Exact.PrimeFlag
