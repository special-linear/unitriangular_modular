module

public import FixedModulusAsymptotics.Lower.Refined.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Simultaneous induction on word length and passage to the full languages -/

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

private theorem plain_bound (h : Bounds d m N) (i : Fin d) (s t : ℤˣ) :
    Bound τ (A₀ m (N+1) i s t) (λ₀/2) := by
  have rest := (bound_nil pos).union ((h.start (down i) t).union (h.heavy i s t))
  apply (((bound_letter pos (down i,t)).cat ((bound_runs pos small (i,s) 1).cat rest pos)
    pos).weaken (show τ * (τ^1/(1-τ) * (1+(R/2+S/2))) ≤ λ₀/2 by norm_num)).subset
  rintro w ⟨c,U,rfl,hp⟩
  exact join (show run (down i) t 1 ∈ one _ _ from rfl) (join (run_mem (by omega)) hp.same)

private theorem via_bound (h : Bounds d m N) (i : Fin d) (s t r : ℤˣ) :
    Bound τ (A₁ m (N+1) i s t r) (λ₁/4) := by
  have long := (h.start (down (down i)) r).cat
    ((bound_runs pos small (i,s) 2).cat (h.t₂ i s) pos) pos
  have cost := (bound_letter pos (down i,t)).cat ((window_bound h i s t A r).union long) pos
  apply (cost.weaken (show τ * (τ * transfer A / 2 + R/2 * (ℓ * Q)) ≤ λ₁/4 by
    norm_num [transfer])).subset
  rintro w ⟨V,c,U,rfl,hp,hV⟩
  apply join (show run (down i) t 1 ∈ one _ _ from rfl)
  cases c with
  | zero => exact Or.inl ⟨0,V,U,rfl,hp,hV,fun _ => rfl⟩
  | succ c =>
    exact Or.inr (join hV (join (run_mem (by omega)) (tail_short hp.rest (by omega))))

private theorem flip_bound (h : Bounds d m N) (i : Fin d) (s t : ℤˣ) :
    Bound τ (Opp m (N+1) i s t 0) (β/2) := by
  have cost := (bound_letter pos (down i,t)).cat
    ((bound_letter pos (i,-s)).union (Bound.both_le (a := τ * transfer B)
      (window_bound h i s t B))) pos
  apply (cost.weaken (show τ * (τ + τ * transfer B) ≤ β/2 by norm_num [transfer])).subset
  rintro w ⟨b,V,c,U,rfl,hp,he⟩
  have : b = 0 := by omega
  subst b
  have := hp.opposite.2
  subst c
  apply join (show run (down i) t 1 ∈ one _ _ from rfl)
  rcases hp.low with he | hv | hv
  · subst V
    rw [hp.finish]
    exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨0,V,U,rfl,hp,hv,fun _ => rfl⟩)
  exact Or.inr (Or.inr ⟨0,V,U,rfl,hp,hv,fun _ => rfl⟩)

private theorem tall_bound (h : Bounds d m N) (i : Fin d) (s t : ℤˣ) :
    Bound τ (Opp m (N+1) i s t 1) (γ/2) := by
  have rest := (bound_nil pos).union ((h.start (down i) (-t)).union (h.long i (-s) (-t)))
  have stop := (bound_letter pos (i,-s)).union ((bound_runs pos small (i,-s) 2).cat rest pos)
  have long := (Bound.both_le (h.start (down (down i)))).cat
    ((bound_runs pos small (i,-s) 2).cat (h.t₂ i (-s)) pos) pos
  have cost := (bound_runs pos small (down i,t) 2).cat
    (stop.union ((Bound.both_le (a := τ * transfer C) (window_bound h i s t C)).union long)) pos
  apply (cost.weaken (show ℓ * ((τ + ℓ * (1+(R/2+q/2))) +
    (τ * transfer C + R * (ℓ * Q))) ≤ γ/2 by norm_num [transfer])).subset
  rintro w ⟨b,V,c,U,rfl,hp,he⟩
  cases b with
  | zero => contradiction
  | succ b =>
    apply join (run_mem (by omega : 2 ≤ b+1+1))
    rcases hp.low with he | hv
    · subst V
      rw [List.nil_append]
      left
      cases c with
      | zero => rw [hp.finish]; exact Or.inl rfl
      | succ c => exact Or.inr (join (run_mem (by omega)) (long_stop hp))
    right
    cases c with
    | zero =>
      rcases hv with hv | hv
      · exact Or.inl (Or.inl ⟨_,V,U,rfl,hp,hv,fun h => (h rfl).elim⟩)
      exact Or.inl (Or.inr ⟨_,V,U,rfl,hp,hv,fun h => (h rfl).elim⟩)
    | succ c =>
      exact Or.inr (join hv (join (run_mem (by omega)) (tail_short hp.rest (by omega))))

private theorem nothing {L : Lang d} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ w ∈ L, False) : Bound τ L x := by
  intro u hu
  have he : u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => h w (hu w hw)
  rwa [he,Finset.sum_empty]

private theorem no_start {w : Word d} (h : w ∈ Start m 0 i s) : False := by
  have he := h.2.2.1
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.2.2.2)] at he
  contradiction

private theorem zero : Bounds d m 0 := by
  have no_back {i : Fin d} {s t : ℤˣ} {w : Word d} {a : ℕ} (h : w ∈ Back m 0 i s a t) : False := by
    have he := h.2.1
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1.2.2.2)] at he
    contradiction
  constructor
  · exact fun _ _ => nothing (by norm_num) (fun _ hw => no_start hw)
  · exact fun _ _ _ => nothing (by norm_num) (fun _ hw => no_back hw)
  · exact fun _ _ _ => nothing (by norm_num) (fun _ hw => no_back hw)
  · exact fun _ _ _ => nothing (by norm_num) (fun _ hw => no_back hw.1)
  · intro i s t
    apply nothing (by norm_num)
    rintro w ⟨_,_,_,hp⟩
    exact no_start hp.nextX
  · intro i s t r
    apply nothing (by norm_num)
    rintro w ⟨_,_,_,_,hp,_⟩
    exact no_start hp.nextX
  all_goals
    intro i s t
    apply nothing (by norm_num)
    rintro w ⟨_,_,_,_,_,hp,_⟩
    exact no_start hp.nextX

private theorem step (h : Bounds d m N) (h' : Bounds d m (N-1)) : Bounds d m (N+1) := by
  have many (j : Fin d) (t : ℤˣ) : Bound τ (Many m N j t) (τ*p+ℓ*q) :=
    (Bound.syllable_le pos small (Bound.both_le (h'.short j t))
      (Bound.both_le (h'.long j t))).subset many_sub
  have heavy (i : Fin d) (s t : ℤˣ) :
      Bound τ (belowReturn m (N+1) i t ∪ Opp m (N+1) i s t 1) (S/2) :=
    (((many (down i) t).cat (Bound.both_le (h.start i)) pos).union
      (tall_bound h i s t)).weaken (by norm_num)
  have same (i : Fin d) (s t : ℤˣ) :=
    (heavy i s t).union ((plain_bound h i s t).union
      (Bound.both_le (a := λ₁/2) (fun r => (via_bound h i s t r).weaken (by norm_num))))
  refine ⟨?_,?_,?_,?_,plain_bound h,via_bound h,flip_bound h,tall_bound h⟩
  · intro i s
    exact ((Bound.syllable_le pos small (h.t₁ i s) (h.t₂ i s)).subset start_sub).weaken
      (by norm_num)
  · intro i s t
    apply (((same i s t).union (flip_bound h i s t)).weaken
      (show S/2+(λ₀/2+λ₁/2)+β/2 ≤ p/2 by norm_num)).subset
    intro w hw
    rcases classes hw with hh | hc | ⟨_,ha | ⟨r,ha⟩ | ⟨_,hb⟩⟩
    · exact Or.inl (Or.inl (Or.inl hh))
    · exact Or.inl (Or.inl (Or.inr hc))
    · exact Or.inl (Or.inr (Or.inl ha))
    · exact Or.inl (Or.inr (Or.inr (mem_both (F := A₁ m (N+1) i s t) r ha)))
    exact Or.inr hb
  · intro i s t
    apply ((same i s t).weaken (show S/2+(λ₀/2+λ₁/2) ≤ q/2 by norm_num)).subset
    intro w hw
    rcases classes hw with hh | hc | ⟨_,ha | ⟨r,ha⟩ | ⟨he,_⟩⟩
    · exact Or.inl (Or.inl hh)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (mem_both (F := A₁ m (N+1) i s t) r ha))
    contradiction
  intro i s t
  apply (heavy i s t).subset
  intro w hw
  rcases classes hw.1 with hh | hc | ⟨hs,_⟩
  · exact Or.inl hh
  · exact Or.inr hc
  exact False.elim (hw.2 hs)

theorem weight (n m : ℕ) : WeightBound n m τ R := by
  have all (l : ℕ) : Bounds (n-1) m l := by
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      cases l with
      | zero => exact zero
      | succ k => exact step (ih _ (by omega)) (ih _ (by omega))
  intro i
  apply Bound.hasSum pos
  intro u hu
  let l := u.sup (fun w => w.length)
  apply Bound.both_le (F := Start m l i) ((all l).start i) u
  intro w hw
  obtain ⟨ha,he,hs⟩ := hu w hw
  have hl : w.length ≤ l := Finset.le_sup (f := fun z => z.length) hw
  have hb : Below i w := fun a hh => Finset.mem_Iic.mp (hs a hh)
  cases w with
  | nil => simp at he
  | cons a w =>
    have hi : a.1 = i := by simpa using he
    exact mem_both (F := Start m l i) a.2 ⟨ha,hb,by simp [← hi],hl⟩

end

end Syllables.Refined

end UnitriangularModularDiameter.FixedModulus
