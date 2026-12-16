module

public import FixedModulusDiameter.Classification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

/-! # The simultaneous weight bounds of Lemma 14 -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {d m : ℕ}

namespace Syllables

variable {N : ℕ} {t p q R Q S A B : ℝ}

theorem Bound.both_le {F : ℤˣ → Lang d} {a : ℝ} (h : ∀ s, Bound t (F s) (a / 2)) :
    Bound t (both F) a :=
  ((h 1).union (h (-1))).weaken (by linarith)

theorem Bound.syllable_le (ht : 0 ≤ t) (ht' : t < 1)
    {i : Fin d} {s : ℤˣ} {F : ℕ → Lang d} {a b : ℝ}
    (h₁ : Bound t (F 0) a) (h₂ : Bound t (F 1) b) :
    Bound t (syllable i s F) (t*a + (t^2 / (1-t))*b) :=
  ((bound_letter ht _).cat h₁ ht).union ((bound_runs ht ht' _ 2).cat h₂ ht)

/-- Bounds for words of at most N letters. All initial signs are prescribed.
The return classes also prescribe the sign of the intervening lower color. -/
structure Estimates (d m N : ℕ) (t p q R Q S : ℝ) : Prop where
  start : ∀ (i : Fin d) s, Bound t (Start m N i s) (R/2)
  many : ∀ (i : Fin d) s, Bound t (Many m N i s) (Q/2)
  heavy : ∀ (i : Fin d) s v, Bound t (Heavy m N i s 0 v) (S/2)
  short : ∀ (i : Fin d) s v, Bound t (Back m N i s 0 v) (p/2)
  long : ∀ (i : Fin d) s v, Bound t (Back m N i s 1 v) (q/2)

private theorem empty_bound {U : Lang d} {a : ℝ} (h : 0 ≤ a)
    (hu : ∀ w ∈ U, False) : Bound t U a := by
  intro s hs
  rw [Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => hu w (hs w hw)), Finset.sum_empty]
  exact h

private theorem estimates_zero (hp : 0 ≤ p) (hq : 0 ≤ q) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) : Estimates d m 0 t p q R Q S := by
  have hb (i : Fin d) (s v : ℤˣ) (a : ℕ) (w : Word d) (h : w ∈ Back m 0 i s a v) :
      False := by
    have hl := h.1.2.2.2
    have he := h.2.1
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)] at he
    contradiction
  constructor
  · intro i s
    apply empty_bound (by positivity)
    rintro w ⟨_,_,he,hl⟩
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)] at he
    contradiction
  · intro i s
    apply empty_bound (by positivity)
    rintro w ⟨b,V,_,h | h⟩
    · exact hb i s 1 _ V h
    exact hb i s (-1) _ V h
  · exact fun i s v => empty_bound (by positivity) fun w hw => hb i s v 0 w hw.1
  · exact fun i s v => empty_bound (by positivity) (hb i s v 0)
  · exact fun i s v => empty_bound (by positivity) (hb i s v 1)

private theorem tail_bound (ht : 0 ≤ t)
    (hs : ∀ (i : Fin d) s, Bound t (Start m N i s) (R/2))
    (i : Fin d) (s : ℤˣ) (a : ℕ) (b : ℝ)
    (hb : ∀ v, Bound t (Back m N i s a v) (b/2)) :
    Bound t (Tail m N i s a) (1+R+b) := by
  have h := (bound_nil ht).union ((Bound.both_le (hs (down i))).union (Bound.both_le hb))
  exact (h.subset tail_sub).weaken (by linarith)

private theorem estimates_step (ht : 0 ≤ t) (ht' : t < 1)
    (ih : Estimates d m N t p q R Q S)
    (hQ : Q = 2*t*p + 2*t^2/(1-t)*q)
    (hR : (2*t + 2*t^2/(1-t))*(1+R) + Q = R)
    (hS : S = Q*R + (2*t^2/(1-t))/2 * (R^2 + 2*t + (2*t^2/(1-t))*(1+R+q)))
    (hA : A = (2*t)/2 * (R^2 + (2*t + 2*t^2/(1-t))*(1+(R+S)/2)))
    (hB : B = (2*t)^2/2 * (1+R*(1+R+p)))
    (hp : S+A+B ≤ p) (hq : S+A ≤ q) :
    Estimates d m (N+1) t p q R Q S := by
  rw [mul_div_assoc] at hQ hR
  have lower (i : Fin d) := Bound.both_le (ih.start i)
  have short (i : Fin d) (s : ℤˣ) := tail_bound ht ih.start i s 0 p (ih.short i s)
  have long (i : Fin d) (s : ℤˣ) := tail_bound ht ih.start i s 1 q (ih.long i s)
  have hstart (i : Fin d) (s : ℤˣ) : Bound t (Start m (N+1) i s) (R/2) := by
    apply Bound.subset _ start_sub
    apply Bound.weaken (Bound.syllable_le ht ht' (short i s) (long i s))
    linarith
  have case₁ (i : Fin d) (s v : ℤˣ) : Bound t (caseS m N i s v) (S/2) := by
    let j := down i
    have many := (ih.many j v).cat (lower i) ht
    have lo := (lower (down j)).cat (ih.start i (-s)) ht
    have stop := (bound_letter ht (i,-s)).union
      ((bound_runs ht ht' (i,-s) 2).cat (long i (-s)) ht)
    apply (many.union ((bound_runs ht ht' (j,v) 2).cat (lo.union stop) ht)).weaken
    rw [hS]
    exact le_of_eq (by ring)
  have case₂ (i : Fin d) (s v : ℤˣ) : Bound t (caseA m N i s v) (A/2) := by
    let j := down i
    have lo := (lower (down j)).cat (ih.start i s) ht
    have rest := (bound_nil ht).union ((ih.start j v).union (ih.heavy i s v))
    have ret := (bound_runs ht ht' (i,s) 1).cat rest ht
    apply ((bound_letter ht (j,v)).cat (lo.union ret) ht).weaken
    rw [hA]
    apply le_of_eq
    have : 0 < 1-t := by linarith
    field_simp
    ring
  have case₃ (i : Fin d) (s v : ℤˣ) : Bound t (caseB m N i s v) (B/2) := by
    have ret := bound_letter ht (i,-s)
    have lo := (lower (down (down i))).cat (ret.cat (short i (-s)) ht) ht
    apply ((bound_letter ht (down i,v)).cat (ret.union lo) ht).weaken
    rw [hB]
    exact le_of_eq (by ring)
  constructor
  · exact hstart
  · intro i s
    apply Bound.subset _ many_sub
    apply Bound.weaken (Bound.syllable_le ht ht'
      (Bound.both_le (ih.short i s)) (Bound.both_le (ih.long i s)))
    linarith
  · exact fun i s v => (case₁ i s v).subset heavy_sub
  · intro i s v
    apply (((case₁ i s v).union ((case₂ i s v).union (case₃ i s v))).weaken
      (show S/2 + (A/2 + B/2) ≤ p/2 by linarith)).subset
    intro w hw
    exact (parse_cases hw).imp_right fun h => h.2.imp_right And.right
  · intro i s v
    apply (((case₁ i s v).union (case₂ i s v)).weaken (show S/2 + A/2 ≤ q/2 by linarith)).subset
    intro w hw
    exact (parse_cases hw).imp_right fun h => h.2.resolve_right (fun he => by omega)
/-- Pass from finite truncations to the full family. -/
private theorem untruncate
    (h : ∀ l, Estimates d m l t p q R Q S) (i : Fin d) : Bound t (W m i) R := by
  intro u hu
  let l := u.sup (fun w => w.length)
  apply Bound.both_le (F := Start m l i) ((h l).start i) u
  intro w hw
  obtain ⟨ha,he,hs⟩ := hu w hw
  have hl : w.length ≤ l := Finset.le_sup (f := fun z => z.length) hw
  have hb : Below i w := fun a hh => Finset.mem_Iic.mp (hs a hh)
  cases w with
  | nil => simp at he
  | cons a w =>
    have hi : a.1 = i := by simpa using he
    exact mem_both (F := Start m l i) a.2 ⟨ha,hb,by simp [← hi],hl⟩

theorem uniform {n : ℕ} (ht : 0 < t) (ht3 : t < 1 / 3) (hp : 0 < p) (hq : 0 < q) :
    let s := 2*t
    let ℓ := 2*t^2/(1-t)
    let f := s+ℓ
    let Q := s*p+ℓ*q
    let R := (f+Q)/(1-f)
    let S := Q*R+ℓ/2*(R^2+s+ℓ*(1+R+q))
    let A := s/2*(R^2+f*(1+(R+S)/2))
    let B := s^2/2*(1+R*(1+R+p))
    S+A+B ≤ p → S+A ≤ q → WeightBound n m t R := by
  intro s ℓ f Q R S A B h₁ h₂
  have ht1 : t < 1 := by linarith
  have ht' : 0 < 1-t := by linarith
  have hf : 0 < 1-f := by
    dsimp [f,s,ℓ]
    field_simp
    linarith
  have hs : 0 < s := by unfold s; positivity
  have hl : 0 < ℓ := by unfold ℓ; positivity
  have hq' : 0 < Q := by unfold Q; positivity
  have hr : 0 < R := by unfold R; have : 0 < f := add_pos hs hl; positivity
  have hS : 0 < S := by unfold S; positivity
  have eq : f * (1+R) + Q = R := by
    have h : R*(1-f) = f+Q := div_mul_cancel₀ _ hf.ne'
    linarith
  have h (l : ℕ) : Estimates (n-1) m l t p q R Q S := by
    induction l with
    | zero => exact estimates_zero hp.le hq.le hr.le hq'.le hS.le
    | succ l ih => exact estimates_step ht.le ht1 ih rfl eq rfl rfl rfl h₁ h₂
  exact fun i => (untruncate h i).hasSum ht.le

end Syllables

end UnitriangularModularDiameter.FixedModulus
