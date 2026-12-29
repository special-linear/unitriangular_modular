module

public import FixedModulusAsymptotics.Lower.Refined.Classes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Deriving the two rows for each return class -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Syllables.Refined

variable {d m N : ℕ} {i j k : Fin d} {s t r : ℤˣ}

set_option maxHeartbeats 800000

inductive Kind | A | B | C

open Kind

def ret (D : Kind) (s : ℤˣ) := match D with
  | A => s
  | B | C => -s

def forbidden (D : Kind) (r : ℤˣ) := ret D r
def sign (neg : Bool) (t : ℤˣ) := if neg then -t else t

/-- The two rows for each D correspond to a bare z and to zW. -/
def mask (D : Kind) (bare neg : Bool) : Mask := match D with
  | A => ⟨!(bare && neg), true, true, !neg, true⟩
  | B => ⟨!bare, !bare, !neg, false, false⟩
  | C => ⟨!bare, !bare, true, false, false⟩

private theorem insert_low {P W : Word d} {v u : ℤˣ} {e : ℕ}
    (hj : j.val+1 = i.val) (hf : Far j W)
    (h : Improves m i (P ++ run i v 1 ++ run j u e ++ run i s 1)) :
    Improves m i (P ++ W ++ run i v 1 ++ run j u e ++ run i s 1) := by
  obtain ⟨l,y,L,hl,hlen,he⟩ := h
  have hi : Far i W := fun x hx => by have := hf x hx; omega
  refine ⟨l,y,L ++ W,hl,?_,?_⟩
  · simp only [List.length_append] at hlen ⊢
    omega
  change Word.eval (((l,y)::L) ++ W) m = _
  rw [Word.eval_append, he]
  simp only [Word.eval_append, mul_assoc]
  rw [(hi.commute v 1 (m := m)).left_comm, (hf.commute u e (m := m)).left_comm,
    (hi.commute s 1 (m := m)).eq]

variable {D : Kind} {b : ℕ} {W U : Word d} {bare : Bool}

theorem allowed (neg : Bool) (hj : j.val+1 = i.val) (hk : k.val+1 = j.val)
    (ej : j = down i) (ek : k = down j)
    (hb : D ≠ C → b = 0) (hw : Far j W) (he : bare = true → W = [])
    (ha : Admissible m (run i s 1 ++ run j t (b+1) ++ run k r 1 ++ W ++
      run i (ret D s) 1 ++ U)) :
    Allowed (mask D bare neg) i (ret D s) (sign neg t) (forbidden D r) U := by
  constructor
  · intro l L h
    rw [← ej, ← ek] at h
    by_cases hbare : bare = true
    · subst bare
      have := he rfl
      subst W
      cases D with
      | A =>
        have := hb (by intro h; cases h)
        subst b
        cases neg
        · simp [mask]
        cases l
        · exfalso
          apply (aZ (m := m) hj hk s t r).exclude rfl
          apply (Admissible.append (v := L) ?_).1
          rw [h] at ha
          exact ha
        simp [mask]
      | B | C =>
        exfalso
        apply (bcZ (m := m) hj hk s t r (sign neg t) (b+1) (l+1)).exclude rfl
        apply (Admissible.append (v := L) ?_).1
        rw [h] at ha
        simpa only [List.append_assoc, List.append_nil, List.nil_append, run_succ, run,
          List.replicate_succ, List.replicate_zero, List.cons_append, ret, forbidden] using ha
    cases D <;> simp [mask,hbare]
  intro l V v L hf h
  rw [← ej] at h
  have ht : Admissible m (run i s 1 ++ run j t (b+1) ++ run k r 1 ++ W ++
      run i (ret D s) 1 ++ run j (sign neg t) (l+1) ++ V ++ run i v 1) := by
    apply (Admissible.append (v := L) ?_).1
    rw [h] at ha
    simpa only [List.append_assoc, run,List.replicate_succ,List.replicate_zero,
      List.nil_append,List.cons_append] using ha
  cases D with
  | A =>
    cases l with
    | succ => simp [mask]
    | zero =>
      cases neg
      · simp [mask]
      by_cases hv : v = s
      · simp [hv,ret,mask]
      have := hb (by intro h; cases h)
      subst b
      have := (signs s v).resolve_left hv
      subst v
      exact False.elim (((insert_low hj hw (aX hj hk s t r)).across hf).exclude rfl ht)
  | B =>
    by_cases hv : v = -s
    · subst v
      cases l with
      | succ => simp [ret]
      | zero =>
        cases neg
        · simp [mask,ret]
        have := hb (by intro h; cases h)
        subst b
        exact False.elim (((insert_low hj hw (bX hj hk s t r)).across hf).exclude rfl ht)
    have := (signs s v).resolve_right hv
    subst v
    exact False.elim (((insert_low hj hw
      (bcX hj hk s t r (sign neg t) (b+1) (l+1))).across hf).exclude rfl ht)
  | C =>
    rcases signs s v with he | he <;> subst v
    · exact False.elim (((insert_low hj hw
        (bcX hj hk s t r (sign neg t) (b+1) (l+1))).across hf).exclude rfl ht)
    simp [mask,ret]

theorem long_stop {a c : ℕ}
    (h : Pattern m N i s a t (b+1) [] (-s) (c+1) U) :
    U ∈ atom [] ∪ (Start m (N-1) (down i) (-t) ∪ Back m (N-1) i (-s) 1 (-t)) := by
  by_cases hu : U = []
  · exact Or.inl hu
  obtain ⟨v,hv,_⟩ := tail_first h.rest hu
  rcases signs t v with hv' | hv'
  · subst v
    obtain ⟨w,rfl⟩ : ∃ w, U = (down i,t)::w := by
      cases U with
      | nil => contradiction
      | cons x w => exact ⟨w,by simp_all⟩
    exfalso
    apply (cY (m := m) h.adj s t b c).exclude rfl
    apply (Admissible.append (v := w) ?_).1
    have ha := (shorten h).adm
    simpa only [List.append_assoc,run,List.replicate_succ,List.replicate_zero,
      List.nil_append,List.cons_append] using ha
  subst v
  by_cases hh : Hit i U
  · exact Or.inr (Or.inr ⟨tail_short h.rest (by omega),hv,hh⟩)
  exact Or.inr (Or.inl ⟨h.rest.1.append.2,tail_below h.rest hh,hv,h.rest.2.2.2⟩)

end Syllables.Refined

end UnitriangularModularDiameter.FixedModulus
