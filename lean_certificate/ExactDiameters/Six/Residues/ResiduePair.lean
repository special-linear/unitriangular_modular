module

public import SixResidues
public import ExactDiameters.Six.Residues.RelayRestore
meta import SixResidues
import Mathlib.Tactic.FinCases

/-! # Six-row arithmetic in the two residue fields -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Chinese

set_option autoImplicit false

set_option maxHeartbeats 1300000

theorem pair_projections (g : M) : pair (ternary g) (binary g) = g := by
  have he : ∀ a : R 5, mix (head a.val) (head a.val) = a := by decide
  simp only [ternary,binary,pair,he]

private theorem mixed_letter :
    ∀ (a : R 2) (b : R 1) (s : Bool), mix (a + sign s) (b + sign s) = mix a b + sign s := by
  decide

private theorem mixed_move : ∀ (a c : R 2) (b d : R 1) (s : Bool),
    mix (a + sign s*c) (b + sign s*d) = mix a b + sign s*mix c d := by decide

theorem move_pair (g : T) (b : B) (i : Color) (s : Bool) :
    move (pair g b) (i,s) = pair (move g (i,s)) (move b (i,s)) := by
  fin_cases i <;> simp only [move,left,pair,mixed_letter,mixed_move]

theorem flip_pair (s : ℕ) (g : T) (b : B) : flip s (pair g b) = pair (flip s g) b := by
  have h : ∀ (a : R 2) (d : R 1) (x y : Bool),
      mix (sign x*a*sign y) d = sign x*mix a d*sign y := by decide
  have h' : ∀ (a : R 2) (d : R 1) (x : Bool), mix (sign x*a) d = sign x*mix a d := by decide
  simp only [flip,pair,h,h']

theorem signed_slot {c : Classes} (h : complete c = true) (t : T) :
    addr c t < c.reps.size ∧ ∃ s < 32, flip s (rep c (addr c t)) = t := by
  have hi : Relay.code t < trits := Relay.code_lt t
  have he := Slices.spec h (Relay.code t) (Nat.zero_le _) (by simpa using hi)
  simp only [slotOK,Relay.read_code,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  exact ⟨he.1,_,Nat.mod_lt _ (by decide),he.2⟩

theorem parity_lt (b : B) : parity b < 2 := (b.a01+b.a12+b.a23+b.a34+b.a45).isLt

theorem index_lt (b : B) : indexB b < size :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Relay.code_lt b)

private theorem checked_indices : every validIndex 32768 = true := by native_decide

theorem valid_index (b : B) :
    recover (parity b) (indexB b) = b ∧
    ∀ i : Color, ∀ s : Bool,
      parity (move b (i,s)) = 1-parity b ∧
      source (switches i) (indexB b) = indexB (move b (i,s)) := by
  have h := every_spec checked_indices (Relay.code b) (Relay.code_lt b)
  simp only [validIndex,Relay.read_code,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro i s
  obtain ⟨⟨he,hp⟩,hs⟩ := h.2 i (List.mem_finRange i)
  cases s
  · exact ⟨hp,hs⟩
  · rw [← he]; exact ⟨hp,hs⟩

theorem zero_index (b : B) (hp : parity b = 0) (hi : indexB b = 0) : b = zero := by
  have he := (valid_index b).1
  rw [hp,hi] at he
  exact he.symm

end UnitriangularModularDiameter.Exact.FoldedSix.Chinese
