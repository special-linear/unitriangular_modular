module

public import FixedModulusAsymptotics.Lower.Refined.Transitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Exact rational estimates for the six continuation transitions -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Syllables.Refined

variable {d m N : ℕ} {i j k : Fin d} {s t r : ℤˣ}

set_option maxHeartbeats 800000

noncomputable section

open Kind

local notation "τ" => (50 / 317 : ℝ)
local notation "R" => (11 / 10 : ℝ)
local notation "p" => (866689 / 1000000 : ℝ)
local notation "q" => (676165 / 1000000 : ℝ)
local notation "S" => (389737 / 1000000 : ℝ)
local notation "λ₀" => (103078 / 1000000 : ℝ)
local notation "λ₁" => (183350 / 1000000 : ℝ)
local notation "β" => (190524 / 1000000 : ℝ)
local notation "γ" => (45052 / 1000000 : ℝ)
local notation "P" => (1 + R + p)
local notation "Q" => (1 + R + q)
local notation "ℓ" => (τ^2/(1-τ))

private theorem pos : 0 ≤ τ := by norm_num
private theorem small : τ < 1 := by norm_num

structure Bounds (d m N : ℕ) : Prop where
  start : ∀ (i : Fin d) s, Bound τ (Start m N i s) (R/2)
  short : ∀ (i : Fin d) s t, Bound τ (Back m N i s 0 t) (p/2)
  long : ∀ (i : Fin d) s t, Bound τ (Back m N i s 1 t) (q/2)
  heavy : ∀ (i : Fin d) s t, Bound τ (Heavy m N i s 0 t) (S/2)
  plain : ∀ (i : Fin d) s t, Bound τ (A₀ m N i s t) (λ₀/2)
  via : ∀ (i : Fin d) s t r, Bound τ (A₁ m N i s t r) (λ₁/4)
  flip : ∀ (i : Fin d) s t, Bound τ (Opp m N i s t 0) (β/2)
  tall : ∀ (i : Fin d) s t, Bound τ (Opp m N i s t 1) (γ/2)

theorem Bounds.t₁ (h : Bounds d m N) (i : Fin d) (s : ℤˣ) :
    Bound τ (Tail m N i s 0) P :=
  ((bound_nil pos).union ((Bound.both_le (h.start (down i))).union
    (Bound.both_le (h.short i s)))).subset tail_sub |>.weaken (by norm_num)

theorem Bounds.t₂ (h : Bounds d m N) (i : Fin d) (s : ℤˣ) :
    Bound τ (Tail m N i s 1) Q :=
  ((bound_nil pos).union ((Bound.both_le (h.start (down i))).union
    (Bound.both_le (h.long i s)))).subset tail_sub |>.weaken (by norm_num)

private def keep (b : Bool) (x : ℝ) : ℝ := if b then x else 0
private def pair (b : Bool) (x : ℝ) : ℝ := x + keep b x

private theorem gate {L : Lang d} {x : ℝ} (b : Bool) (h : Bound τ L x) :
    Bound τ (permit b L) (keep b x) := by
  cases b
  · intro u hu
    have e : u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => by cases (hu w hw).1)
    rw [e,
      Finset.sum_empty]
    exact le_rfl
  exact h.subset fun _ hw => hw.2

private theorem select {F : ℤˣ → Lang d} {x : ℝ} (b : Bool) (r : ℤˣ)
    (h : ∀ z, Bound τ (F z) x) : Bound τ (pick b r F) (pair b x) :=
  (h (-r)).union (gate b (h r))

private def value (g : Mask) : ℝ :=
  τ^1/(1-τ) +
  (pair g.zs (τ * (R/2 + p/2 * (1+R))) +
  (pair g.zl (ℓ * (R/2 + q/2 * (1+R))) +
  (keep g.same (λ₀/2 + pair g.zs (λ₁/4)) +
  (keep g.opp (β/2) + keep g.long (γ/2)))))

private theorem parts (h : Bounds d m N) (i : Fin d) (s t r : ℤˣ) (g : Mask) :
    Bound τ (pieces m N i s t r g) (value g) := by
  let j := down i
  have rest := (bound_nil pos).union (Bound.both_le (h.start i))
  refine (bound_runs pos small (j,t) 1).union ((select g.zs r ?_).union
    ((select g.zl r ?_).union ((gate g.same ((h.plain i s t).union
      (select g.zs r (h.via i s t)))).union ((gate g.opp (h.flip i s t)).union
        (gate g.long (h.tall i s t))))))
  · intro z
    exact (bound_letter pos (j,t)).cat ((h.start (down j) z).union
      ((h.short j t z).cat rest pos)) pos
  intro z
  exact (bound_runs pos small (j,t) 2).cat ((h.start (down j) z).union
    ((h.long j t z).cat rest pos)) pos

def tested (m N : ℕ) (i : Fin d) (s t r : ℤˣ) (D : Kind) (bare : Bool) : Lang d :=
  atom [] ∪ (pieces m N i (ret D s) t (forbidden D r) (mask D bare false) ∪
    pieces m N i (ret D s) (-t) (forbidden D r) (mask D bare true))

/-- Upper endpoints of the six dot products. -/
def price (D : Kind) (bare : Bool) : ℝ :=
  (match D, bare with
  | A, true => 2595302
  | A, false => 2871427
  | B, true => 2007055
  | B, false => 2587899
  | C, true => 2104431
  | C, false => 2731113 : ℝ) / 1000000

private theorem check (D : Kind) (b : Bool) :
    1 + (value (mask D b false) + value (mask D b true)) ≤ price D b := by
  cases D <;> cases b <;> norm_num [value,mask,keep,pair,price]

theorem test_cost (h : Bounds d m N) (i : Fin d) (s t r : ℤˣ) (D : Kind) (b : Bool) :
    Bound τ (tested m N i s t r D b) (price D b) :=
  ((bound_nil pos).union ((parts h _ _ _ _ _).union (parts h _ _ _ _ _))).weaken (check D b)

end

end Syllables.Refined

end UnitriangularModularDiameter.FixedModulus
