module

public import FixedModulusAsymptotics.Upper.Schedules.Paths
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Checking local schedules by replaying the signed taps -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Paths

open Binary

variable {d m : ℕ}

variable {S T : List ℕ} {a x y : ZMod m} {n : ℕ}

theorem EitherSign.neg (h : EitherSign x y) : EitherSign (-x) y := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  exact Or.inl (neg_neg _)

theorem Flow.neg (h : Flow m S T x y n) : Flow m S T (-x) (-y) n := by
  induction h with
  | stop => exact .stop
  | skip _ ih => exact .skip ih
  | mark h _ ih => exact .mark h.neg ih
  | tap h _ ih => exact .tap h.neg (by simpa only [neg_add] using ih)

theorem Flow.choose (h : Flow m S T 0 x n) (he : EitherSign x y) : Flow m S T 0 y n := by
  rcases he with rfl | rfl
  · exact h
  simpa using h.neg

def same (m x y : ℕ) : Bool := x % m == y % m || x % m + y % m == m

private theorem cast_mod (m x : ℕ) : ((x % m : ℕ) : ZMod m) = x := by
  simp

private theorem same_sign {a b : ℕ} (h : same m a b = true) :
    EitherSign (a : ZMod m) b := by
  simp only [same,Bool.or_eq_true,beq_iff_eq] at h
  rw [← cast_mod m a,← cast_mod m b]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  exact Or.inr (eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add,h]; simp))

/-- The base-five instructions are end, add, subtract, advance input, mark output.
Fuel exhaustion rejects the witness. -/
def replay (m y : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, S, T, x, n, c =>
    match c % 5, S, T, n with
    | 0, _, [], 0 => same m x y
    | 1, a::_, _, l+1 => replay m y k S T (x+a) l (c/5)
    | 2, a::_, _, l+1 => replay m y k S T (x+(m-a%m)) l (c/5)
    | 3, _::s, _, _ => replay m y k s T x n (c/5)
    | 4, _, b::t, _ => same m x b && replay m y k S t x n (c/5)
    | _, _, _, _ => false

private theorem sound_aux (hm : 0 < m) {k x n c y : ℕ} (h : replay m y k S T x n c = true) :
    ∃ z, EitherSign z (y : ZMod m) ∧ Flow m S T x z n := by
  induction k generalizing S T x n c with
  | zero => contradiction
  | succ k ih =>
    unfold replay at h
    split at h
    · exact ⟨_,same_sign h,.stop⟩
    · obtain ⟨z,hz,hf⟩ := ih h
      rw [Nat.cast_add] at hf
      exact ⟨_,hz,.tap (Or.inl rfl) hf⟩
    · obtain ⟨z,hz,hf⟩ := ih h
      have he (a : ℕ) : ((m-a%m : ℕ) : ZMod m) = -(a : ZMod m) := by
        rw [Nat.cast_sub (Nat.mod_lt _ hm).le, cast_mod]
        simp
      rw [Nat.cast_add,he] at hf
      exact ⟨_,hz,.tap (Or.inr rfl) hf⟩
    · obtain ⟨z,hz,hf⟩ := ih h
      exact ⟨_,hz,.skip hf⟩
    · obtain ⟨hm,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨z,hz,hf⟩ := ih h
      exact ⟨_,hz,.mark (same_sign hm) hf⟩
    · contradiction

theorem replay_sound {k c y : ℕ} (hm : 0 < m) (h : replay m y k S T 0 n c = true) :
    Flow m S T 0 (y : ZMod m) n := by
  obtain ⟨z,hz,hf⟩ := sound_aux hm h
  rw [Nat.cast_zero] at hf
  exact hf.choose hz

end Paths

end UnitriangularModularDiameter.FixedModulus
