module

public import UnitriangularModularDiameter.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The binary first-row construction in Proposition 3 -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Binary

set_option autoImplicit false

variable {d m k l : ℕ}

private def Cost (g : Unitriangular d m) (k : ℕ) : Prop :=
  ∀ u, (cayleyGraph d m).edist u (u * g) ≤ (k : ℕ∞)

variable {a b : Unitriangular d m}

private theorem Cost.weaken (h : Cost a k) (hle : k ≤ l) : Cost a l :=
  fun u => (h u).trans (by exact_mod_cast hle)

private theorem Cost.mul (ha : Cost a k) (hb : Cost b l) : Cost (a * b) (k + l) := by
  intro u
  rw [← mul_assoc, Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add (ha u) (hb (u * a)))

private theorem Cost.inv (ha : Cost a k) : Cost a⁻¹ k := by
  intro u
  rw [SimpleGraph.edist_comm]
  simpa using ha (u * a⁻¹)

private theorem trivialCost : Cost (1 : Unitriangular d m) 0 := by
  intro u
  simp

private def X (i : Fin d) (z : ℤ) : Unitriangular d m :=
  generator m i ^ z

private theorem costX (i : Fin d) (z : ℤ) : Cost (X (m := m) i z) z.natAbs := by
  have step : Cost (generator m i) 1 := by
    intro u
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    by_cases h : u = u * generator m i
    · exact Or.inr h
    exact Or.inl ((cayleyGraph_adj_iff _ _).mpr ⟨h, i, Or.inl (by simp)⟩)
  have hp (n : ℕ) : Cost (generator m i ^ n) n := by
    induction n with
    | zero => simpa using (trivialCost (d := d) (m := m))
    | succ n ih => rw [pow_succ]; exact ih.mul step
  rcases Int.natAbs_eq z with h | h <;> unfold X
  · rw [h, zpow_natCast]; exact hp _
  · rw [h, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact (hp _).inv

private theorem matrixX (i : Fin d) (z : ℤ) :
    matrix (X (m := m) i z) = Matrix.transvection i.castSucc i.succ (z : ZMod m) := by
  unfold X generator
  rw [← rootElement_one_zpow]
  rfl

private theorem col (g : Unitriangular d m) (i : Fin d) (z : ℤ) (r : Fin (d + 1)) :
    matrix (g * X i z) r i.succ =
      matrix g r i.succ + (z : ZMod m) * matrix g r i.castSucc := by
  change (matrix g * matrix (X (m := m) i z)) r i.succ = _
  rw [matrixX, Matrix.mul_transvection_apply_same]

private theorem other (g : Unitriangular d m) (i : Fin d) (z : ℤ) (r j : Fin (d + 1))
    (h : j ≠ i.succ) : matrix (g * X i z) r j = matrix g r j := by
  change (matrix g * matrix (X (m := m) i z)) r j = _
  rw [matrixX, Matrix.mul_transvection_apply_of_ne (i := i.castSucc) (j := i.succ) r j h]

private def Fixed (r : ℕ) (g : Unitriangular d m) : Prop :=
  ∀ i : Fin (d + 1), i.val < r → matrix g i = (1 : SquareMatrix d m) i

private theorem row_mul (i : Fin (d + 1)) (h : matrix a i = matrix b i)
    (g : Unitriangular d m) : matrix (a * g) i = matrix (b * g) i := by
  funext j
  change (matrix a * matrix g) i j = (matrix b * matrix g) i j
  simp only [Matrix.mul_apply, h]

private theorem row_cancel (i : Fin (d + 1)) (h : matrix a i = matrix b i) :
    matrix (a * b⁻¹) i = (1 : SquareMatrix d m) i := by
  have he := row_mul i h b⁻¹
  rw [mul_inv_cancel] at he
  exact he

private theorem fixedOne (r : ℕ) : Fixed r (1 : Unitriangular d m) := fun _ _ => rfl

private theorem Fixed.mul {r : ℕ} (ha : Fixed r a) (hb : Fixed r b) : Fixed r (a * b) := by
  intro i hi
  have h := row_mul (b := 1) i (ha i hi) b
  rw [one_mul] at h
  exact h.trans (hb i hi)

private theorem Fixed.inv {r : ℕ} (ha : Fixed r a) : Fixed r a⁻¹ := by
  intro i hi
  have h := row_cancel (a := 1) i (ha i hi).symm
  rwa [one_mul] at h

private theorem fixedX (r : ℕ) (i : Fin d) (hi : r ≤ i.val) (z : ℤ) :
    Fixed r (X (m := m) i z) := by
  intro j hj
  funext l
  have h : j ≠ i.castSucc := by simp only [Ne, Fin.ext_iff, Fin.val_castSucc]; omega
  rw [matrixX]
  simp [Matrix.transvection, Ne.symm h]

private def Sign (z : ℤ) : Prop := z = 1 ∨ z = -1

private theorem Sign.square {x : ℤ} (h : Sign x) : (x : ZMod m) * x = 1 := by
  rcases h with rfl | rfl <;> simp

private theorem Sign.prod {x y : ℤ} (hx : Sign x) (hy : Sign y) :
    (x * y).natAbs = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Sweep the adjacent colors in increasing order to build the row of Q. -/
private theorem sweep (r : Fin d) (e : Fin (d + 1) → ℤ) (he : ∀ j, Sign (e j))
    (n : ℕ) (hn : r.val + 1 ≤ n) (hd : n ≤ d) :
    ∃ Q : Unitriangular d m, Cost Q (n - r.val - 1) ∧ Fixed (r.val + 1) Q ∧
      (∀ j : Fin (d + 1), n < j.val → matrix Q r.succ j = 0) ∧
      ∀ j : Fin (d + 1), r.val < j.val → j.val ≤ n →
        matrix Q r.succ j = (e r.succ : ZMod m) * e j := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, trivialCost.weaken (by omega), fixedOne _, ?_, ?_⟩
    · intro j hj
      exact Matrix.one_apply_ne (by simp only [Ne, Fin.ext_iff, Fin.val_succ]; omega : r.succ ≠ j)
    intro j hj hj'
    have h : j = r.succ := by simp only [Fin.ext_iff, Fin.val_succ]; omega
    rw [h, matrix_diagonal, (he _).square]
  | succ n hn ih =>
    obtain ⟨Q,hc,hf,hzQ,hq⟩ := ih (by omega)
    let i : Fin d := ⟨n, hd⟩
    let z := e i.castSucc * e i.succ
    have hz : z.natAbs = 1 := (he _).prod (he _)
    refine ⟨Q * X i z, (hc.mul (costX _ _)).weaken (by omega),
      hf.mul (fixedX _ _ hn _), ?_, ?_⟩
    · intro j hj
      rw [other _ _ _ _ _ (by simp [Ne, Fin.ext_iff, i]; omega)]
      exact hzQ j (by omega)
    intro j hj hj'
    by_cases heq : j = i.succ
    · subst j
      rw [col, hq i.castSucc hn le_rfl]
      have hzero : matrix Q r.succ i.succ = 0 := hzQ _ (by dsimp [i]; omega)
      rw [hzero, zero_add]
      unfold z
      rw [Int.cast_mul]
      linear_combination (e r.succ : ZMod m) * (e i.succ : ZMod m) * (he i.castSucc).square
    · rw [other _ _ _ _ _ heq]
      exact hq j hj (by simp [Fin.ext_iff, i] at heq; omega)

private theorem signedCost (i : Fin d) (z : ℤ) (hz : Sign z) (n : ℕ) :
    Cost (X (m := m) i (z * n)) n := by
  apply (costX _ _).weaken
  rcases hz with rfl | rfl <;> simp

private theorem insert_digit (g Q : Unitriangular d m) (r : Fin d) (z : ℤ)
    (j : Fin (d + 1)) :
    matrix (g * X r z * Q) r.castSucc j =
      matrix (g * Q) r.castSucc j + (z : ZMod m) * matrix Q r.succ j := by
  change (matrix (g * X (m := m) r z) * matrix Q) r.castSucc j =
    (matrix g * matrix Q) r.castSucc j + _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h : (z : ZMod m) * matrix Q r.succ j =
      ∑ i : Fin (d + 1), if i = r.succ then (z : ZMod m) * matrix Q i j else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = r.succ
  · subst i
    rw [col, matrix_diagonal, mul_one, add_mul, ite_eq_left rfl]
  · rw [other _ _ _ _ _ hi, ite_eq_right hi, add_zero]

private def OddRep (k : ℕ) (x : ZMod m) : Prop :=
  ∃ a : ℤ, (a : ZMod m) = x ∧ a.natAbs < 2 ^ k ∧ a % 2 = 1

private theorem peel {x : ZMod m} (hk : 1 ≤ k) (hx : OddRep (k + 1) x) :
    ∃ e : ℤ, Sign e ∧ OddRep k (x - (e : ZMod m) * (↑(2 ^ k : ℕ) : ZMod m)) := by
  obtain ⟨a, rfl, ha, ho⟩ := hx
  rw [pow_succ] at ha
  have he : 2 ^ k = (2 ^ (k-1) : ℕ) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  by_cases h : a ≥ 0
  · refine ⟨1, Or.inl rfl, a - (↑(2 ^ k : ℕ) : ℤ), by simp, ?_, ?_⟩ <;> omega
  · refine ⟨-1, Or.inr rfl, a + (↑(2 ^ k : ℕ) : ℤ), by simp, ?_, ?_⟩ <;> omega

/-- At the lowest bit, omit the leading inverse sweep. Higher bits
are inserted by conjugation so that the previously built row is preserved. -/
private theorem build (r : Fin d) (hk : 1 ≤ k) (y : Fin (d + 1) → ZMod m)
    (hy : ∀ j, r.val < j.val → OddRep k (y j)) :
    ∃ V : Unitriangular d m, Cost V ((2*k-1) * (d-r.val-1) + (2^k-1)) ∧
      Fixed r.val V ∧ ∀ j, r.val < j.val → matrix V r.castSucc j = y j := by
  induction k, hk using Nat.le_induction generalizing y with
  | base =>
    have aux (j : Fin (d+1)) : ∃ z : ℤ, Sign z ∧ (r.val < j.val → (z : ZMod m) = y j) := by
      by_cases hj : r.val < j.val
      · obtain ⟨a,ha,hl,ho⟩ := hy j hj
        exact ⟨a, by unfold Sign; norm_num at hl; omega, fun _ => ha⟩
      exact ⟨1, Or.inl rfl, fun h => (hj h).elim⟩
    choose e he hy' using aux
    obtain ⟨Q,hc,hf,_,hq⟩ := sweep (m := m) r e he d r.isLt le_rfl
    refine ⟨1 * X r (e r.succ * ↑(1:ℕ)) * Q,
      ((trivialCost.mul (signedCost _ _ (he _) _)).mul hc).weaken (by omega),
      ((fixedOne _).mul (fixedX _ _ le_rfl _)).mul (fun i hi => hf i (by omega)), ?_⟩
    intro j hj
    rw [insert_digit, one_mul, hf _ (Nat.lt_succ_self _), Matrix.one_apply_ne
      (show r.castSucc ≠ j by simp only [Ne, Fin.ext_iff, Fin.val_castSucc]; omega),
      hq _ hj (Nat.le_of_lt_succ j.isLt), ← hy' j hj, zero_add]
    simp only [Nat.cast_one, mul_one, ← mul_assoc, (he r.succ).square, one_mul]
  | succ k hk ih =>
    have aux (j : Fin (d+1)) : ∃ z : ℤ, Sign z ∧ (r.val < j.val →
        OddRep k (y j - (z : ZMod m) * (↑(2 ^ k : ℕ) : ZMod m))) := by
      by_cases hj : r.val < j.val
      · obtain ⟨z,hz,hz'⟩ := peel hk (hy j hj)
        exact ⟨z,hz,fun _ => hz'⟩
      exact ⟨1, Or.inl rfl, fun h => (hj h).elim⟩
    choose e he hy' using aux
    obtain ⟨V,hv,hfv,hrow⟩ := ih _ hy'
    obtain ⟨Q,hc,hf,_,hq⟩ := sweep (m := m) r e he d r.isLt le_rfl
    have hf' : Fixed r.val Q := fun i hi => hf i (by omega)
    refine ⟨V * Q⁻¹ * X r (e r.succ * ↑(2^k : ℕ)) * Q,
      (((hv.mul hc.inv).mul (signedCost _ _ (he _) _)).mul hc).weaken ?_,
      ((hfv.mul hf'.inv).mul (fixedX _ _ le_rfl _)).mul hf', ?_⟩
    · rw [pow_succ, show 2*(k+1)-1 = 2*k-1+2 by omega, Nat.add_mul]
      have : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
      omega
    intro j hj
    rw [insert_digit, inv_mul_cancel_right, hrow j hj, hq j hj (Nat.le_of_lt_succ j.isLt),
      Int.cast_mul, Int.cast_natCast]
    linear_combination (↑(2 ^ k : ℕ) : ZMod m) * (e j : ZMod m) * (he r.succ).square

private theorem adjust (x y : ZMod m) [NeZero m] (h : m / 2 < 2 ^ k) (hx : OddRep k x) :
    ∃ z : ℤ, z.natAbs ≤ 1 ∧ OddRep k (y + (z : ZMod m) * x) := by
  obtain ⟨a, rfl, ha, ho⟩ := hx
  have hb := (ZMod.natAbs_valMinAbs_le y).trans_lt h
  by_cases hy : y.valMinAbs % 2 = 1
  · exact ⟨0, by decide, y.valMinAbs, by simp, hb, hy⟩
  by_cases he : (y.valMinAbs + a).natAbs < 2 ^ k
  · exact ⟨1, by decide, y.valMinAbs + a, by simp, he, by omega⟩
  exact ⟨-1, by decide, y.valMinAbs - a, by simp [sub_eq_add_neg], by omega, by omega⟩

private theorem prepare (g : Unitriangular d m) (r : Fin d) [NeZero m]
    (hk : 1 ≤ k) (hm : m / 2 < 2 ^ k)
    (n : ℕ) (hn : r.val ≤ n) (hd : n ≤ d) :
    ∃ P : Unitriangular d m, Cost P (n - r.val) ∧ Fixed r.val P ∧
      ∀ j : Fin (d+1), r.val ≤ j.val → j.val ≤ n → OddRep k (matrix (g * P) r.castSucc j) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, trivialCost.weaken (by omega), fixedOne _, ?_⟩
    intro j hj hj'
    have h : j = r.castSucc := Fin.ext (by simp; omega)
    rw [h, mul_one, matrix_diagonal]
    exact ⟨1, by simp, Nat.one_lt_pow (by omega) (by decide), by decide⟩
  | succ n hn ih =>
    obtain ⟨P,hc,hf,hp⟩ := ih (by omega)
    let i : Fin d := ⟨n, hd⟩
    obtain ⟨z,hz,hz'⟩ := adjust _ (matrix (g * P) r.castSucc i.succ)
      hm (hp i.castSucc hn le_rfl)
    refine ⟨P * X i z, (hc.mul (costX _ _)).weaken (by omega), hf.mul (fixedX _ _ hn _), ?_⟩
    intro j hj hj'
    rw [← mul_assoc]
    by_cases he : j = i.succ
    · subst j
      rw [col]
      exact hz'
    rw [other _ _ _ _ _ he]
    exact hp j hj (by simp [Fin.ext_iff, i] at he; omega)

/-- Match row r and clear it by right multiplication by the inverse word. -/
private theorem clear (g : Unitriangular d m) (r : Fin d) (hg : Fixed r.val g)
    [NeZero m] (hk : 1 ≤ k) (hm : m / 2 < 2 ^ k) :
    ∃ T : Unitriangular d m, Cost T (2*k*(d-r.val-1) + 2^k) ∧ Fixed (r.val+1) (g * T) := by
  obtain ⟨P,hc,hp,hy⟩ := prepare g r hk hm d r.isLt.le le_rfl
  obtain ⟨V,hv,hf,hrow⟩ := build r hk (matrix (g * P) r.castSucc)
    (fun j hj => hy j hj.le (Nat.le_of_lt_succ j.isLt))
  refine ⟨P * V⁻¹, (hc.mul hv.inv).weaken ?_, ?_⟩
  · have he : 2*k*(d-r.val-1) = (2*k-1)*(d-r.val-1) + (d-r.val-1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
    have : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    omega
  rw [← mul_assoc]
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · exact ((hg.mul hp).mul hf.inv) i h
  have he : i = r.castSucc := Fin.ext h
  subst i
  apply row_cancel
  funext j
  rcases lt_trichotomy j r.castSucc with hj | rfl | hj
  · rw [matrix_of_lt _ hj, matrix_of_lt _ hj]
  · rw [matrix_diagonal, matrix_diagonal]
  · exact (hrow j hj).symm

private theorem reduce [NeZero m] (hk : 1 ≤ k) (hm : m / 2 < 2 ^ k) (c : ℕ)
    (hc : c ≤ d) (g : Unitriangular d m) (hg : Fixed (d-c) g) :
    Cost g (k*c*(c-1) + 2^k*c) := by
  induction c generalizing g with
  | zero =>
    rw [Nat.sub_zero] at hg
    have h : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      change matrix g i j = (1 : SquareMatrix d m) i j
      by_cases hi : i.val < d
      · rw [hg i hi]
      by_cases he : j = i
      · subst j; rw [matrix_diagonal, Matrix.one_apply_eq]
      rw [matrix_of_lt g (show j < i by omega), Matrix.one_apply_ne (Ne.symm he)]
    rw [h]
    exact trivialCost.weaken (by omega)
  | succ c ih =>
    let r : Fin d := ⟨d - (c+1), by omega⟩
    obtain ⟨T,ht,hf⟩ := clear g r hg hk hm
    have hr : r.val + 1 = d - c := by dsimp [r]; omega
    rw [hr] at hf
    have h := (ih (by omega) _ hf).mul ht.inv
    rw [mul_inv_cancel_right] at h
    apply h.weaken
    rw [show d-r.val-1 = c by omega]
    cases c <;> simp only [Nat.succ_sub_one] <;> ring_nf <;> omega

theorem upper (d : ℕ) (hm : 2 ≤ m) :
    let k := Nat.log 2 m
    diameter d m ≤ (k*d*(d-1) + 2^k*d : ℕ) := by
  let _ : NeZero m := ⟨by omega⟩
  have hk : 1 ≤ Nat.log 2 m := Nat.log_pos (by decide) hm
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [pow_succ] at h
  apply SimpleGraph.ediam_le_iff.mpr
  intro u v
  simpa using reduce hk (by omega : m / 2 < 2 ^ Nat.log 2 m) d le_rfl (u⁻¹ * v)
    (by intro i hi; omega) u

end UnitriangularModularDiameter.FixedModulus.Binary
