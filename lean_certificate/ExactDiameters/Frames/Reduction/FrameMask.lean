module

public import FrameRelay
public import ExactDiameters.Frames.Reduction.FrameCover
public import ExactDiameters.Six.Residues.ResidueTail

/-! # Reading the mask of simultaneous endpoint tests -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q i j n start : ℕ} {E : Type} {o : Ops k q E} {ps : Plans k q E}
    {p : Lift k E} {f : ℕ → Bool}

private theorem lookup (gs : List (Ends q)) (f : Ends q → ℕ) (g : Ends q) :
    let v := gs.map fun x => (x,f x)
    (match v.find? (fun p => p.1 == g) with
      | some p => p.2
      | none => f g) = f g := by
  dsimp only
  split
  · rename_i p he
    have hh := List.find?_some he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    have hx : x = g := eq_of_beq hh
    subst x
    rfl
  · rfl

theorem gate_eq (hi : i < width k q) :
    atV (gate o ps p) i = asMask (atV (groups o ps p) i) := by
  rw [groups_eq hi]
  dsimp only [gate]
  rw [atV_ofFn _ hi,atV_ofFn _ hi]
  exact lookup _ _ _

theorem asMask_hit {l : List ℕ} (h : i ∈ l) : (asMask l).testBit i = true := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l j ih =>
    rw [asMask,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.testBit_or,
      Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,Bool.or_eq_true]
    rcases List.mem_append.mp h with h|h
    · exact Or.inl (ih h)
    · exact Or.inr (decide_eq_true (List.mem_singleton.mp h).symm)

theorem masks_hit (hi : i < 64*n) (hf : f i = true) : (masks f n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [masks,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i < 64*n
    · exact Or.inl (ih h)
    right
    rw [Nat.testBit_shiftLeft,decide_eq_true (Nat.le_of_not_gt h),Bool.true_and]
    change Bits.hit _ _ = true
    have hu : i-64*n < 64 := by omega
    rw [FoldedSix.packed _ _ _ _ hu,ite_eq_left hu,Nat.add_sub_of_le (by omega)]
    exact hf

theorem active_hit {c : Chart} {a : ByteArray} {bound h : ℕ}
    (hi : i < n) (hl : bound ≤ dist a (index c h i)) :
    (active c a bound h n).testBit i = true := by
  apply masks_hit (by unfold words; omega)
  exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hi,decide_eq_true hl⟩

theorem scan_sound {z : ℕ} (hs : scan f start n z = true) (hz : z.testBit i = true) :
    f (start+i) = true := by
  induction n generalizing start z i with
  | zero =>
    rw [scan,beq_iff_eq] at hs
    simp [hs] at hz
  | succ n ih =>
    rw [scan,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at hs
    rcases hs with rfl|⟨h0,h1⟩
    · simp at hz
    by_cases hi : i < 64
    · refine FoldedSix.Chinese.scanBits_sound h0 hi ?_
      change (z % 2^64).testBit i = true
      rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
      exact hz
    have he : (z >>> 64).testBit (i-64) = true := by
      rwa [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
    rw [show start+i = start+64+(i-64) by omega]
    exact ih h1 he

end UnitriangularModularDiameter.Exact.Frames.Relay
