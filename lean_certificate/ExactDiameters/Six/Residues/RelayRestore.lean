module

public import SixRelay
public import ExactDiameters.Six.Scans.DirectCover
meta import ExactDiameters.Six.Chart.FoldedChart
meta import ExactDiameters.Six.Chart.FoldedCoordinates
import Mathlib.Tactic.FinCases

/-! # Recovering every signed orientation of a lifted block -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Relay

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {q : ℕ} {f : E q → Bool} {b : E q}

theorem code_lt (g : E q) : code g < (q+1)^15 := by
  unfold code
  repeat' apply push_lt
  simp

private theorem next_digit (x : R q) (y n : ℕ) :
    pushDigit x y / (q+1)^(n+1) = y / (q+1)^n := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, show pushDigit x y / (q+1) = y from drop_push x y]

theorem read_code (g : E q) : read q (code g) = g := by
  simp only [code, read, next_digit, pow_zero, Nat.div_one, head_push]

/-- A logical index set for the continuation. Computation only calls the
predicate on individual matrices, so this list is never materialized. -/
def accepted (f : E q → Bool) : List ℕ :=
  (List.range ((q+1)^15)).filter fun k => f (read q k)

theorem accepted_key (h : f b = true) : exceptional (accepted f) b = true := by
  refine List.any_eq_true.mpr ⟨code b, List.mem_filter.mpr
    ⟨List.mem_range.mpr (code_lt b),by rwa [read_code]⟩, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨0,List.mem_range.mpr (by decide),?_⟩
  have he : flip 0 b = b := by simp [flip,sign]
  simp only [read_code,he,beq_self_eq_true,Bool.true_or]

private theorem colors_onto (s : Fin 5 → ℤˣ) : ∃ i < 32, colors i = s := by
  have enum : ∀ a b c d e : Bool, ∃ i : Fin 32,
      colors i.val 0 = unit a ∧ colors i.val 1 = unit b ∧ colors i.val 2 = unit c ∧
        colors i.val 3 = unit d ∧ colors i.val 4 = unit e := by native_decide
  have ex (i : Fin 5) : ∃ b, unit b = s i := by
    rcases Int.units_eq_one_or (s i) with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  obtain ⟨a,ha⟩ := ex 0
  obtain ⟨b,hb⟩ := ex 1
  obtain ⟨c,hc⟩ := ex 2
  obtain ⟨d,hd⟩ := ex 3
  obtain ⟨e,he⟩ := ex 4
  obtain ⟨u,h0,h1,h2,h3,h4⟩ := enum a b c d e
  refine ⟨u.val,u.isLt,?_⟩
  funext i
  fin_cases i
  · exact h0.trans ha
  · exact h1.trans hb
  · exact h2.trans hc
  · exact h3.trans hd
  · exact h4.trans he

theorem restore_sound (h : Named (accepted (restore f)) b) : f b = true := by
  obtain ⟨k,hk,y,s,ho,he⟩ := h
  obtain ⟨i,hi,rfl⟩ := colors_onto s
  have hb : decode (flip i (read q k)) = y := by
    apply matrix_injective
    rw [matrix_flip i hi,read_key,decode_pack]
    exact (undo_signs _ he).symm
  have hh := (List.mem_filter.mp hk).2
  have ht := List.all_eq_true.mp hh i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at ht
  have inj : Function.Injective (decode (q := q)) := Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
  rcases ho with h|h|h|h
  · have := inj (hb.trans h)
    exact this ▸ ht.1.1
  · have hu : inv (flip i (read q k)) = b := inj (by rw [decode_inv,hb,h,inv_inv])
    exact hu ▸ ht.2.1
  · have hu : mirror (flip i (read q k)) = b := by
      apply inj
      apply matrix_injective
      rw [decode_mirror,hb,h,reflect_reflect]
    exact hu ▸ ht.1.2
  · have hu : mirror (inv (flip i (read q k))) = b := by
      apply inj
      apply matrix_injective
      rw [decode_mirror,decode_inv,hb,reflected_inverse h,inv_inv,reflect_reflect]
    exact hu ▸ ht.2.2

end UnitriangularModularDiameter.Exact.FoldedSix.Relay
