module

public import FixedModulusAsymptotics.Lower.Refined.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Splitting the intervening lower word at its first syllable -/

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

variable {D : Kind} {b : ℕ} {V U : Word d}

def window (m N : ℕ) (i : Fin d) (s t r : ℤˣ) (D : Kind) : Lang d :=
  {w | ∃ b V U, w = V ++ (run i (ret D s) 1 ++ U) ∧
    Pattern m (N+1) i s 0 t b V (ret D s) 0 U ∧
    V ∈ Start m N (down (down i)) r ∧ (D ≠ C → b = 0)}

def other (m N : ℕ) (k : Fin d) (r : ℤˣ) : Lang d :=
  cat (runs (k,r) 2) (Tail m N k r 1) ∪ cat (one k r) (both (Back m N k r 0))

def cover (m N : ℕ) (i : Fin d) (s t r : ℤˣ) (D : Kind) : Lang d :=
  let k := down (down i)
  let x := one i (ret D s)
  cat (other m N k r) (cat x (Tail m N i (ret D s) 0)) ∪
  cat (one k r) (cat x (tested m N i s t r D true) ∪
    cat (both (Start m N (down k))) (cat x (tested m N i s t r D false)))

theorem window_sub : window m N i s t r D ⊆ cover m N i s t r D := by
  rintro w ⟨b,V,U,rfl,hp,hV,hb⟩
  let k := down (down i)
  have hx : run i (ret D s) 1 ∈ one i (ret D s) := rfl
  have ht : U ∈ Tail m N i (ret D s) 0 := hp.rest
  obtain ⟨n,W,rfl,hw,_⟩ := first_run hV
  have hw' := tail_mono hw (M := N) (by omega)
  cases n with
  | succ n =>
    exact Or.inl (join (Or.inl (join (run_mem (by omega : 2 ≤ n+1+1))
      (tail_short hw' (by omega)))) (join hx ht))
  | zero =>
    have hz : run k r 1 ∈ one k r := rfl
    by_cases hh : Hit k W
    · obtain ⟨z,he,_⟩ := tail_first hw' (by rintro rfl; simp [Hit] at hh)
      exact Or.inl (join (Or.inr (join hz
        (mem_both (F := Back m N k r 0) z ⟨hw',he,hh⟩))) (join hx ht))
    have hj := hp.adj
    have hk : k.val+1 = (down i).val := by
      have := hp.far (k,r) (by simp [k,run])
      dsimp [k, down] at *
      omega
    have hf : Far (down i) W := by
      intro x hx'
      have h := tail_below hw' hh x hx'
      change x.1 ≤ down k at h
      by_cases he : x.1 = k
      · exact False.elim (hh ⟨x,hx',he⟩)
      have := hw'.2.1 x hx'
      omega
    have hu (e : Bool) (he : e = true → W = []) : U ∈ tested m N i s t r D e := by
      by_cases h0 : U = []
      · exact Or.inl h0
      obtain ⟨v,hv,_⟩ := tail_first ht h0
      have hh' : U ∈ Start m N (down i) v ∨ U ∈ Back m N i (ret D s) 0 v := by
        by_cases hit : Hit i U
        · exact Or.inr ⟨ht,hv,hit⟩
        exact Or.inl ⟨ht.1.append.2,tail_below ht hit,hv,ht.2.2.2⟩
      have ha := hp.adm
      rw [← List.append_assoc _ (run _ _ _) W] at ha
      rcases signs t v with hv' | hv' <;> subst v
      · exact Or.inr (Or.inl (pieces_mem hh' (allowed false hj hk rfl rfl hb hf he ha)))
      exact Or.inr (Or.inr (pieces_mem hh' (allowed true hj hk rfl rfl hb hf he ha)))
    rw [List.append_assoc]
    right
    apply join hz
    by_cases he : W = []
    · have h := hu true (fun _ => he)
      rw [he,List.nil_append]
      exact Or.inl (join hx h)
    obtain ⟨v,hv,_⟩ := tail_first hw' he
    exact Or.inr (join (mem_both (F := Start m N (down k)) v
      ⟨hw'.1.append.2,tail_below hw' hh,hv,hw'.2.2.2⟩) (join hx (hu false (by simp))))

def transfer (D : Kind) : ℝ :=
  (match D with | A => 3112744 | B => 2828792 | C => 2909206 : ℝ) / 1000000

private theorem check (D : Kind) :
    (ℓ * Q + τ * p) * (τ * P) +
      τ * (τ * price D true + R * (τ * price D false)) ≤ τ * transfer D / 2 := by
  cases D <;> norm_num [price,transfer]

theorem window_bound (h : Bounds d m N) (i : Fin d) (s t : ℤˣ) (D : Kind) (r : ℤˣ) :
    Bound τ (window m N i s t r D) (τ * transfer D / 2) := by
  let k := down (down i)
  have hz := bound_letter pos (k,r)
  have hx := bound_letter pos (i,ret D s)
  have ho := ((bound_runs pos small (k,r) 2).cat (h.t₂ k r) pos).union
    (hz.cat (Bound.both_le (h.short k r)) pos)
  have hu (b) := hx.cat (test_cost h i s t r D b) pos
  exact (((ho.cat (hx.cat (h.t₁ i _) pos) pos).union
    (hz.cat ((hu true).union ((Bound.both_le (h.start (down k))).cat (hu false) pos))
      pos)).weaken (check D)).subset window_sub

end

end Syllables.Refined

end UnitriangularModularDiameter.FixedModulus
