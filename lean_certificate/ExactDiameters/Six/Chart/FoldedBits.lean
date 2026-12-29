module

public import SixBatches
public import ExactDiameters.Common.Bits
meta import SixBatches

/-! # Soundness of the row scans -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

open Bits

variable {q i j : Nat}

theorem atN_ofFn {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (hi : i < n) :
    atN (Vector.ofFn f) i = f ⟨i,hi⟩ := by
  simp [atN, getElem!_pos, hi]

theorem packed (p : Nat → Bool) (start n : Nat) (acc : Mask) (hi : i < 64) :
    hit (packMask p start n acc) i =
      if i < n then p (start+i) else hit acc (i-n) := by
  induction n generalizing acc with
  | zero => simp [packMask]
  | succ n ih =>
    rw [packMask, ih, Bits.cons _ _ (by omega)]
    by_cases h : i < n
    · simp [h, Nat.lt_succ_of_lt h]
    by_cases he : i = n
    · subst i; simp
    rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_sub]

private theorem rowBits_eq (c : Chart) (a : ByteArray) (target t h start n : Nat) (acc : Mask) :
    rowBits q c a target t h start n acc =
      packMask (fun r => decide (r < width q) && eligible q c a target t h r) start n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => rw [rowBits, packMask, ih]

theorem chunk_lt (hr : i < width q) : i/64 < chunks q := by unfold chunks; omega

theorem batch_hit {c : Chart} {a : ByteArray} {target t h r : Nat} (hr : r < width q)
    (he : eligible q c a target t h r = true) :
    hit (batch q c a target t h (r/64)).bits (r%64) = true := by
  let i := r%64
  let start := 64*(r/64)
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hh (n : Nat) (hn : i < n) :
      hit (rowBits q c a target t h start n 0) i = true := by
    rw [rowBits_eq, packed _ _ _ _ hi, ite_eq_left hn, show start+i = r by
      unfold start i; omega, decide_eq_true hr, he, Bool.and_self]
  dsimp only [batch]
  unfold start i at hh
  exact hh 64 hi

private theorem byte_lt : ∀ i : Fin 64, bitIndex[i.val]!.toNat < 64 := by native_decide

private theorem get_lt {a : ByteArray} (ha : ∀ i : Fin 64, a[i.val]!.toNat < 64)
    {i : Nat} (hi : i < 64) : a[i]!.toNat < 64 := ha ⟨i,hi⟩

theorem select_lt (v : Mask) : select v < 64 := by
  have hh (z : UInt64) : (z >>> 58).toNat < 64 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    change z.toNat / 288230376151711744 < 64
    have := z.toNat_lt
    omega
  unfold select
  apply get_lt byte_lt
  exact hh _

variable {ps : Plans q} {c : Chart} {a : ByteArray} {keys : List Nat}
    {target t h : Nat} {add : Adds} {rows : Vector Nat (width q)}
    {x : Choice q} {b : Fixed} {start n : Nat} {z : Mask}

theorem scan_sound (hs : scan ps c a keys target t h add rows x b start n z = true)
    (hi : i < 64) (hz : hit z i = true) :
    rowTest ps c a keys target t h add rows x b (start+i) = true := by
  have hn := ne_zero hz
  induction n generalizing z with
  | zero =>
    rw [scan, beq_iff_eq] at hs
    exact (hn hs).elim
  | succ n ih =>
    simp only [scan, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
    rcases hs with h0|⟨ht,hs⟩
    · exact (hn h0).elim
    by_cases he : select z = i
    · rw [← he]; exact ht
    have hv := keep hi (select_lt z) hz he
    exact ih hs hv (ne_zero hv)

end UnitriangularModularDiameter.Exact.FoldedSix
