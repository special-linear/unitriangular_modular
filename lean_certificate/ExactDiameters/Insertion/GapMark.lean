module

public import ExactDiameters.Insertion.GapPacking
public import ExactDiameters.Common.Bits

/-! # The bit marked by a packed scalar product -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

open Insertion Bits

variable {m r : ℕ} [NeZero m]

def part (right : Bool) (start : ℕ) (u : Fin r → ZMod m) : Five :=
  fun i => (feature right start u i).val

def contribution (a b : Fin r → ZMod m) (k : ℕ) :=
  if h : k < r then a ⟨k,h⟩ * b ⟨k,h⟩ else 0

theorem single_contribution (a b : Fin r → ZMod m) (k : ℕ) (i : Fin 5) :
    (↑(part false k a i * part true k b i.rev) : ZMod m) = contribution a b (k+i.val) := by
  simp only [part, Nat.cast_mul, ZMod.natCast_zmod_val, feature, place, Bool.false_eq_true,
    ↓reduceIte, Fin.rev_rev, contribution]
  split <;> simp

theorem dot_contribution (a b : Fin r → ZMod m) (k : ℕ) :
    (↑(dot (part false k a) (part true k b)) : ZMod m) =
      contribution a b k + contribution a b (k+1) + contribution a b (k+2) +
      contribution a b (k+3) + contribution a b (k+4) := by
  unfold dot
  simp only [Nat.cast_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (single_contribution a b k 0) (single_contribution a b k 1))
    (single_contribution a b k 2)) (single_contribution a b k 3)) (single_contribution a b k 4)

def totalDot (a b : Fin r → ZMod m) :=
  dot (part false 0 a) (part true 0 b) + dot (part false 5 a) (part true 5 b)

theorem dot_correct (hr : r ≤ 10) (a b : Fin r → ZMod m) :
    (totalDot a b : ZMod m) = ∑ i, a i*b i := by
  have he : (∑ i ∈ Finset.range r, contribution a b i) = ∑ i, a i*b i := by
    refine Finset.sum_bij (fun i h => (⟨i,Finset.mem_range.mp h⟩ : Fin r))
      (by intros; simp) ?_ ?_ ?_
    · intro i _ j _ he
      exact congrArg Fin.val he
    · intro i _
      exact ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩
    · intro i hi
      simp only [contribution, dite_eq_left (Finset.mem_range.mp hi)]
  have he' : (∑ i ∈ Finset.range r, contribution a b i) =
      ∑ i ∈ Finset.range 10, contribution a b i := by
    apply Finset.sum_subset (Finset.range_mono hr)
    intro i _ h
    simp only [contribution, dite_eq_right (mt Finset.mem_range.mpr h)]
  rw [← he, he', totalDot, Nat.cast_add, dot_contribution, dot_contribution]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceAdd, add_assoc]

theorem part_bound (hm : m ≤ 20) (right : Bool) (j : ℕ) (a : Fin r → ZMod m) (i : Fin 5) :
    part right j a i ≤ 19 := by
  unfold part
  have := ZMod.val_lt (feature right j a i)
  omega

theorem modulo_eq (hm : m ≤ 20) (z : UInt64) : (modulo m z).toNat = z.toNat % m := by
  have he : m.toUInt64.toNat = m := Nat.mod_eq_of_lt (by omega : m < 2^64)
  simp only [modulo, beq_iff_eq]
  split_ifs with h17 h18 h19 h20
  · subst m; rw [UInt64.toNat_mod]; rfl
  · subst m; rw [UInt64.toNat_mod]; rfl
  · subst m; rw [UInt64.toNat_mod]; rfl
  · subst m; rw [UInt64.toNat_mod]; rfl
  · rw [UInt64.toNat_mod, he]

theorem mark_eq (hm : m ≤ 20) (hr : r ≤ 10) (u v : Side m) (a b : Fin r → ZMod m) :
    mark m (encode false u a).lo (encode false u a).hi
      (encode true v b).lo (encode true v b).hi =
      1 <<< (∑ i, a i * b i).val.toUInt64 := by
  unfold mark
  congr 1
  apply UInt64.toNat_inj.mp
  rw [modulo_eq hm, UInt64.toNat_add]
  have term (k : ℕ) := center_eq (part_bound hm false k a) (part_bound hm true k b)
  change (((center (bundle (part false 0 a)) (bundle (part true 0 b))).toNat +
    (center (bundle (part false 5 a)) (bundle (part true 5 b))).toNat) % 2^64) % m = _
  rw [term 0,term 5,← dot_correct hr a b]
  have hd (k : ℕ) := dot_bound (part_bound hm false k a) (part_bound hm true k b)
  have he : totalDot a b < 2^64 := by unfold totalDot; have := hd 0; have := hd 5; omega
  change (totalDot a b % 2^64) % m = ((totalDot a b : ZMod m).val % 2^64)
  rw [Nat.mod_eq_of_lt he,ZMod.val_natCast,Nat.mod_eq_of_lt (by
    have := Nat.mod_lt (totalDot a b) (NeZero.pos m); omega : totalDot a b % m < 2^64)]

end UnitriangularModularDiameter.Exact.GapSearch
