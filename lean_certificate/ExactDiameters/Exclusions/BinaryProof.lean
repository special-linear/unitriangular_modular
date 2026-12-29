module

public import ExactDiameters.Symmetry
public import BinaryFlagSearch
public import FixedModulusDiameter.Potential
public import Mathlib.Algebra.Field.ZMod
public import ExactDiameters.Exclusions.Shortlex

/-! # Correctness of the binary search

The state consists of a triangular row operation matrix, a pivot list,
its inversion number and the colors barred by shortlex minimality.
Only one implication is needed. A shortest word with least color sequence
survives all four tests, so a successful exclusion is a lower bound. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BinaryFlag

open Shortlex FixedModulus FixedModulus.Pivots FixedModulus.Binary

set_option autoImplicit false

variable {n d : ℕ}

def bit (r j : ℕ) : ZMod 2 := if r.testBit j then 1 else 0

def decode (b : Rows n) : Mat n (ZMod 2) := Matrix.of fun i j => bit b[i.val] j.val

def pivot (p : Pivots n) (i : Fin n) : Fin n := p[i.val]

/-- Boolean form of the triangularity condition for finite checking. -/
theorem lower_of_check {K : Type} [Zero K] [DecidableEq K] (B : Mat n K)
    (h : ∀ i j : Fin n, (decide (i < j) && decide (B i j ≠ 0)) = false) :
    ∀ i j, i < j → B i j = 0 := by
  simpa using h

private theorem xor_bit (r t j : ℕ) : bit (r ^^^ t) j = bit r j + bit t j := by
  unfold bit
  rw [Nat.testBit_xor]
  cases r.testBit j <;> cases t.testBit j <;> decide

private theorem col_bit (r : ℕ) (x y j : Fin n) :
    bit (col r x.val y.val) j.val =
      if j = y then bit r y.val + bit r x.val else bit r j.val := by
  unfold col
  split
  · rw [xor_bit]
    by_cases h : j = y
    · subst j
      simp_all [bit]
    · simp_all [bit, ← Fin.ext_iff, Ne.symm h]
  · split <;> simp_all [bit]

private theorem negate_binary (a : ZMod 2) : -a = a := by
  exact (by decide : ∀ t : ZMod 2, -t = t) a

variable (b : Rows n) (p : Pivots n) (x y : Fin n)

private theorem exchange_iff :
    Exchanges (decode b) (pivot p) x y 1 ↔ swaps b p x y = true := by
  simp only [show ∀ (r : Rows n) (i : Fin n), r[i] = r[i.val] from fun _ _ => rfl,
    show ∀ (q : Pivots n) (i : Fin n), q[i] = q[i.val] from fun _ _ => rfl,
    Exchanges, delta, decode, Matrix.of_apply, bit, one_mul, swaps, rises, pivot,
    Bool.or_eq_true, decide_eq_true_eq]
  cases b[y.val].testBit x.val <;> simp [show (1:ZMod 2) + 1 = 0 by decide]

private theorem advance_eq :
    decode (advance b x y (swaps b p x y)) = update (decode b) (pivot p) x y 1 := by
  ext i j
  rw [update_apply]
  simp only [exchange_iff]
  simp only [show ∀ (r : Rows n) (i : Fin n), r[i] = r[i.val] from fun _ _ => rfl,
    one_mul, delta, decode, Matrix.of_apply, advance,
    Vector.getElem_ofFn, Fin.eta, sub_eq_add_neg, negate_binary]
  by_cases h : i = x
  · rw [ite_eq_left h, ite_eq_left h]
    cases e : b[y.val].testBit x.val <;>
      simp only [Bool.false_eq_true, ↓reduceIte, xor_bit, col_bit] <;>
      simp [bit, e, show (1:ZMod 2) + 1 = 0 by decide]
  rw [ite_eq_right h, ite_eq_right h]
  by_cases hy : i = y
  · rw [ite_eq_left hy, ite_eq_left hy]
    by_cases hs : swaps b p x y = true
    · simp [hs, col_bit]
    have hz : b[y.val].testBit x.val = false := by simp_all [swaps]
    rw [ite_eq_right hs, ite_eq_right hs, col_bit]
    simp [bit, hz]
  simp [hy, col_bit]

section

variable {K : Type} [Field K] {B : Mat n K} {c : K} {sw : Bool}

/-- A swap in the pivot vector realizes the abstract change of permutation. -/
theorem permute_eq (hs : Exchanges B (pivot p) x y c ↔ sw = true) :
    pivot (permute p x y sw) = nextPerm B (pivot p) x y c := by
  unfold nextPerm permute
  by_cases e : sw = true
  · rw [ite_eq_left e, ite_eq_left (hs.mpr e)]
    funext i
    simp only [Function.comp_apply, Equiv.swap_apply_def, pivot, Vector.getElem_swap,
      ← Fin.ext_iff]
    split_ifs <;> rfl
  rw [ite_eq_right e, ite_eq_right (mt hs.mp e)]

theorem count_eq (hs : Exchanges B (pivot p) x y c ↔ sw = true)
    (adj : x.val + 1 = y.val) (hi : Function.Injective (pivot p)) :
    invs (pivot (permute p x y sw)) =
      nextCount (invs (pivot p)) p x y sw := by
  have h := invs_swap adj (pivot p)
  rw [permute_eq p x y hs]
  unfold nextPerm nextCount
  have hr : rises p x y = true ↔ pivot p x < pivot p y := decide_eq_true_iff
  have hn := hi.ne (show x ≠ y by omega)
  have he : rises p x y = true → sw = true := fun h => hs.mp (.inl (hr.mp h))
  by_cases e : sw = true
  · rw [ite_eq_left (hs.mpr e), ite_eq_left e]
    by_cases hlt : pivot p x < pivot p y
    · rw [ite_eq_left (hr.mpr hlt)]
      rw [ite_eq_left hlt, ite_eq_right hlt.not_gt] at h
      omega
    rw [ite_eq_right (mt hr.mp hlt)]
    rw [ite_eq_right hlt, ite_eq_left (by omega : pivot p y < pivot p x)] at h
    omega
  rw [ite_eq_right (mt hs.mp e), ite_eq_right (mt he e), ite_eq_right e]

end

private theorem sign_one (a : ℤˣ) : ((a : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> decide

private theorem letter (i : Fin d) (a : ℤˣ) (w : Word d) :
    matrix (Word.eval ((i,a)::w) 2) =
      Matrix.transvection i.castSucc i.succ 1 * matrix (w.eval 2) := by
  change matrix (X (m := 2) i (a : ℤ)) * matrix (w.eval 2) = _
  rw [matrix_letter, sign_one]

private theorem cancel (i : Fin d) (a t : ℤˣ) (w : Word d) :
    Word.eval ((i,a)::(i,t)::w) 2 = w.eval 2 := by
  have he : X (m := 2) i (a : ℤ) = X i (-(t : ℤ)) := by
    apply matrix_injective
    rw [matrix_letter, matrix_letter, Int.cast_neg, sign_one, sign_one, negate_binary]
  change X i (a : ℤ) * (X i (t : ℤ) * w.eval 2) = _
  rw [he]
  simp [X]

private theorem avoid_tail {j : Fin d} {a : ℤˣ} {w : Word d} {mask : ℕ}
    (h : Admissible 2 ((j,a)::w)) (hm : Avoids 2 ((j,a)::w) mask) :
    Avoids 2 w (block mask j.val) := by
  intro i t v hb he hl
  simp only [block, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hb
  have hv : Word.eval ((j,a)::(i,t)::v) 2 = Word.eval ((j,a)::w) 2 :=
    congrArg (fun z => generator 2 j ^ (a : ℤ) * z) he
  rcases hb with (hsmall | heq) | ⟨hfar,hbit⟩
  · exact avoid_commuting h hm (.inl (by omega)) he hl
  · obtain rfl : j = i := Fin.ext heq
    have := (h v ((cancel _ _ _ _).symm.trans hv)).1
    simp only [List.length_cons] at this
    omega
  · refine avoid_commuting h hm (.inr ⟨by omega, ?_⟩) he hl
    convert hbit using 2
    omega

private theorem survives (hd : 3 ≤ d + 1) (w : Word d) (k mask : ℕ)
    (b : Rows (d+1)) (p : Pivots (d+1))
    (hf : Flag (matrix (w.eval 2)) (decode b) (pivot p))
    (ha : Admissible 2 w) (hm : Avoids 2 w mask) (hl : w.length ≤ k) :
    invs (pivot p) ≤ w.length ∧
      check (List.finRange d) k (invs (pivot p)) mask b p = false := by
  induction w generalizing k mask b p with
  | nil =>
    change Flag 1 _ _ at hf
    have hz := terminal hd hf
    unfold potential at hz
    have h0 : invs (pivot p) = 0 := by omega
    cases k <;> simp [h0, check]
  | cons a w ih =>
    obtain ⟨j,a⟩ := a
    cases k with
    | zero => simp at hl
    | succ k =>
      rw [letter] at hf
      let x := j.castSucc
      let y := j.succ
      let e := swaps b p x y
      have ha' := (Admissible.append (u := [(j,a)]) (v := w) ha).2
      have hf' : Flag (matrix (Word.eval w 2)) (decode (advance b x y e))
          (pivot (permute p x y e)) := by
        unfold e
        rw [advance_eq, permute_eq p x y (exchange_iff ..)]
        exact step hf rfl (one_mul _)
      have ht := ih k _ _ _ hf' ha' (avoid_tail ha hm) (by simpa using hl)
      rw [count_eq p x y (exchange_iff b p x y) rfl hf.inj] at ht
      refine ⟨?_, ?_⟩
      · have hb := ht.1
        unfold nextCount at hb
        rw [List.length_cons]
        split_ifs at hb <;> omega
      · have hmask : mask.testBit j.val = false := by
          exact Bool.eq_false_iff.mpr fun hj => hm j a w hj rfl rfl
        apply Bool.eq_false_iff.mpr
        intro h
        rw [check, Bool.and_eq_true, List.all_eq_true] at h
        have hj := h.2 j (List.mem_finRange j)
        have hk := ht.1.trans (show w.length ≤ k by simpa using hl)
        simp only [hmask, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hj
        exact (hj.elim (not_lt_of_ge hk) (by rw [ht.2]; decide))

/-- A triangular pivot certificate and a successful search exclude all words
up to the given budget, regardless of which signs they use. -/
theorem excludes {g : Unitriangular d 2} {k s : ℕ} (hd : 3 ≤ d + 1)
    (b : Rows (d+1)) (p : Pivots (d+1))
    (hf : Flag (matrix g) (decode b) (pivot p)) (hs : invs (pivot p) = s)
    (hc : check (List.finRange d) k s 0 b p = true) : Excludes g k := by
  apply suffices_admissible
  intro w hw ha hl
  rw [← hw] at hf
  have ht := (survives hd w k 0 b p hf ha (by simp [Avoids])
    hl).2
  rw [hs, hc] at ht
  contradiction

end UnitriangularModularDiameter.Exact.BinaryFlag
