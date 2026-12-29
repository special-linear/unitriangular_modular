module

public import ExactDiameters.Six.Residues.ResidueHoles

/-! # Recovering every matrix above a specified length -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Chinese

set_option autoImplicit false

open Bits

variable {c : Classes} {a : Stock c} {k d i n start : ℕ} {u : Mask} {f : ℕ → Bool}
    {test : M → Bool} {g : M}

theorem scanBits_sound (h : scanBits f start n u = true) (hi : i < 64)
    (hu : hit u i = true) : f (start+i) = true := by
  induction n generalizing u with
  | zero =>
    rw [scanBits,beq_iff_eq] at h
    exact (ne_zero hu h).elim
  | succ n ih =>
    simp only [scanBits,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
    rcases h with h|⟨hf,h⟩
    · exact (ne_zero hu h).elim
    by_cases he : select u = i
    · rw [← he]; exact hf
    exact ih h (keep hi (select_lt u) hu he)

theorem scanSet_sound {z : ℕ} (h : scanSet f z = true) (hi : i < size)
    (hz : z.testBit i = true) : f i = true := by
  rw [scanSet,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|h
  · simp at hz
  have ht := every_spec h (i/64) (by unfold size at hi; omega)
  have he : 64*(i/64)+i%64 = i := by omega
  have hm : i%64 < 64 := Nat.mod_lt _ (by decide)
  have hu : hit (z >>> (64*(i/64))).toUInt64 (i%64) = true := by
    change ((z >>> (64*(i/64))) % 2^64).testBit (i%64) = true
    rw [Nat.testBit_mod_two_pow,decide_eq_true hm,Bool.true_and,Nat.testBit_shiftRight,he]
    exact hz
  exact he ▸ scanBits_sound ht hm hu

theorem tail_sound (ha : Certified a) (hl : 20 ≤ k) (hu : k ≤ 25)
    (h : checkTail a k d test = true) (hp : parity (binary g) = k%2)
    (hg : k < len g) : test g = true := by
  by_cases hk : k = 25
  · subst k
    exact (Nat.not_lt.mpr (ha.top_bound g hp) hg).elim
  rw [checkTail,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨hi,s,hs,he⟩ := signed_slot ha.chart (ternary g)
  have hv := Slices.spec (h.resolve_left hk) _ (Nat.zero_le _) (by simpa using hi)
  have hr : (atN (missing a k) (addr c (ternary g))).testBit (indexB (binary g)) = true := by
    by_contra hf
    have hh := ha.reached hl (by omega) hi (Bool.eq_false_iff.mpr hf)
    have hh' := (layer_sound ha.chart k).bound ha.chart hp hh
    rw [pair_projections] at hh'
    omega
  rw [checkRow] at hv
  have hf := scanSet_sound hv (index_lt _) hr
  have ht := List.all_eq_true.mp hf s (List.mem_range.mpr hs)
  rw [← hp,(valid_index (binary g)).1,flip_pair,he,pair_projections] at ht
  exact ht

theorem both_sound (ha : Certified a) (hl : 20 ≤ k) (hu : k ≤ 24)
    (h : checkBoth a k d test = true) (hg : k+2 ≤ len g) : test g = true := by
  rw [checkBoth,Bool.and_eq_true] at h
  by_cases he : parity (binary g) = k%2
  · exact tail_sound ha hl (by omega) h.1 he (by omega)
  have := parity_lt (binary g)
  exact tail_sound ha (by omega) (by omega) h.2 (by omega) (by omega)

end UnitriangularModularDiameter.Exact.FoldedSix.Chinese
