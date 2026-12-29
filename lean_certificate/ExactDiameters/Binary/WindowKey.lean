module

public import ExactDiameters.Binary.WindowPaths
public import ExactDiameters.Binary.WindowGuard

/-! # All binary matrices have keys and the superdiagonal records length parity -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem val_inj {b c : Bool} (h : val b = val c) : b = c := by
  cases b <;> cases c <;> revert h <;> decide

theorem col9_congr {x y : W} (h : small x = small y) : col9 x = col9 y := by
  apply lastBits
  intro i
  have he : matrix (small x) i.castSucc (Fin.last 8) =
      matrix (small y) i.castSucc (Fin.last 8) := by rw [h]
  rw [small_entry _ (Fin.castSucc_lt_last _), small_entry _ (Fin.castSucc_lt_last _)] at he
  exact val_inj he

theorem key_congr {b g : Key} (h : same b g = true) : decode b = decode g := by
  apply ext_upper
  intro i j hij
  rw [big_entry _ hij, big_entry _ hij, (sameBits h).apply i j hij]

def pos (r c : Fin 10) := c.val * (c.val-1) / 2 + r.val

private theorem bit_cast (k i : ℕ) (hk : k < 2 ^ 45) (hi : i < 45) :
    bit k.toUInt64 i = k.testBit i := by
  have h₁ : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have h₂ : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  apply Bool.eq_iff_iff.mpr
  rw [bit, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one,
    UInt64.toNat_shiftRight, h₁, h₂, Nat.mod_eq_of_lt (by omega : i < 64),
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

private theorem bits (n : ℕ) (f : ℕ → Bool) :
    ∃ k < 2^n, ∀ i < n, k.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    refine ⟨k ||| (if f n then 2^n else 0), Nat.or_lt_two_pow
      (hk.trans (by rw [pow_succ]; omega)) ?_, ?_⟩
    · split <;> rw [pow_succ] <;> omega
    intro i hi
    rw [Nat.testBit_or]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hl
    · cases e : f i <;> simp [Nat.testBit_lt_two_pow hk]
    split <;> simp [h _ hl, hl.ne.symm]

private theorem bit_of (x : ZMod 2) : (if x = 1 then 1 else 0 : ZMod 2) = x :=
  (by decide : ∀ t : ZMod 2, (if t = 1 then 1 else 0) = t) x

theorem key_exists (g : G) : ∃ b : Key, decode b = g := by
  classical
  let f (t : ℕ) := decide (∃ i j : Fin 10, i < j ∧ pos i j = t ∧ matrix g i j = 1)
  obtain ⟨k,hl,hk⟩ := bits 45 f
  refine ⟨dense k.toUInt64, ext_upper ?_⟩
  intro i j hij
  have hpos := (by native_decide : ∀ i j : Fin 10, i < j → pos i j < 45) i j hij
  have hinj : ∀ i j r c : Fin 10, i < j → r < c → pos r c = pos i j → r = i ∧ c = j := by
    native_decide
  have he : f (pos i j) = true ↔ matrix g i j = 1 := by
    unfold f
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨r,c,h,he,hm⟩
      obtain ⟨rfl,rfl⟩ := hinj i j r c hij h he
      exact hm
    exact fun h => ⟨i,j,hij,rfl,h⟩
  rw [big_entry _ hij, (denseBits k.toUInt64).apply i j hij]
  change val (bit k.toUInt64 (pos i j)) = _
  rw [bit_cast k _ hl hpos, hk _ hpos, val]
  simp only [he]
  exact bit_of _


theorem named_key : decode (read 6683514372184) = ofKey 9 2 6683514372184 := by
  have checked : ∀ i j : Fin 10, i < j →
      val (entry (read 6683514372184) i.val j.val) =
        ((6683514372184 / 2 ^ (j.val.choose 2 + i.val) : ℕ) : ZMod 2) := by decide
  apply ext_upper
  intro i j h
  rw [big_entry _ h, ofKey, ofUpper_entry _ h]
  exact checked i j h

private theorem cast_eq (x : ZMod 2) : ZMod.castHom (dvd_refl 2) (ZMod 2) x = x := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x with rfl | rfl
  · exact map_zero _
  · exact map_one _

theorem shade_len (g : Key) : val (shade g) = (len g : ZMod 2) := by
  rw [len, ← parity_length (dvd_refl 2), parity, cast_eq]
  have he (i : Fin 9) : firstSuperdiagonal (decode g) i =
      val (entry g i.val (i.val+1)) := big_entry g (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  simp only [shade, val_xor, he, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc]
  rfl

theorem shade_size9 (x : W) : val (shade (embed x)) = (size9 x : ZMod 2) := by
  rw [size9, ← parity_length (dvd_refl 2), parity, cast_eq]
  have he (i : Fin 8) : firstSuperdiagonal (small x) i =
      val (entry (embed x) i.val (i.val+1)) := small_entry x (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have h0 : val (bit (embed x).v 8) = 0 := by change val (bit 0 8) = 0; decide
  simp only [shade, val_xor, he, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc, h0]
  rfl

theorem shade_travel (g : Key) (w : Path) :
    val (shade (travel g w)) = val (shade g) + (w.length : ZMod 2) := by
  induction w generalizing g with
  | nil => simp [travel]
  | cons i w ih =>
    change val (shade (travel (move g i) w)) = _
    rw [ih, stepShade, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hn (b : Bool) : val (!b) = val b + 1 := by cases b <;> decide
    rw [hn, add_assoc, add_comm (1 : ZMod 2)]

end UnitriangularModularDiameter.Exact.DoubleSweep
