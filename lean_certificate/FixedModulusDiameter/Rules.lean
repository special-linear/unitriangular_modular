module

public import FixedModulusDiameter.Weights
import UnitriangularModularDiameter.Selectors
import Mathlib.Tactic.Ring

/-! # Local exclusions between successive syllables -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {d m : ℕ}

namespace Syllables

variable {i j : Fin d} {s t : ℤˣ}

def down (i : Fin d) : Fin d := ⟨i.val-1, by omega⟩

def run (i : Fin d) (s : ℤˣ) (n : ℕ) : Word d := List.replicate n (i,s)

@[simp] theorem run_length (i : Fin d) (s : ℤˣ) (n : ℕ) :
    (run i s n).length = n := List.length_replicate

theorem run_add (i : Fin d) (s : ℤˣ) (a b : ℕ) :
    run i s (a+b) = run i s a ++ run i s b := List.replicate_add ..

theorem run_succ (i : Fin d) (s : ℤˣ) (n : ℕ) :
    run i s (n+1) = (i,s) :: run i s n := List.replicate_succ

theorem signs (s t : ℤˣ) : t = s ∨ t = -s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp

theorem no_inverse (i : Fin d) (s : ℤˣ) :
    ¬ Admissible m [(i,s),(i,-s)] := by
  intro h
  have he : Word.eval ([] : Word d) m = Word.eval [(i,s),(i,-s)] m := by
    simp [Word.eval]
  have := (h _ he).1
  simp at this

def Improves (m : ℕ) (i : Fin d) (w : Word d) : Prop :=
  ∃ (j : Fin d) (s : ℤˣ) (u : Word d), j < i ∧
    u.length + 1 = w.length ∧ Word.eval ((j,s) :: u) m = w.eval m

theorem Improves.exclude {w : Word d} (h : Improves m i w)
    (hw : w.head?.map Prod.fst = some i) : ¬ Admissible m w := by
  intro ha
  obtain ⟨j,s,u,hj,hl,he⟩ := h
  cases w with
  | nil => simp at hw
  | cons a w =>
    have h' : a.1 = i := by simpa using hw
    exact (admissible_iff _ |>.mp ha _ he)
      (List.Shortlex.of_lex (by simpa using hl)
        (List.Lex.rel (show j < a.1 from h'.symm ▸ hj)))

def Far (i : Fin d) (V : Word d) := ∀ a ∈ V, a.1.val + 1 < i.val

theorem Far.commute {V : Word d} (h : Far i V) (s : ℤˣ) (k : ℕ) :
    Commute (V.eval m) ((run i s k).eval m) := by
  have aux : Commute (V.eval m) (generator m i ^ (s : ℤ)) := by
    induction V with
    | nil => simp [Word.eval]
    | cons b V ih =>
      change Commute (generator m b.1 ^ (b.2 : ℤ) * Word.eval V m) _
      exact ((commute_far _ _ (h b (by simp)) _ _).symm).mul_left
        (ih fun a ha => h a (by simp [ha]))
  simpa [run, Word.eval] using aux.pow_right k

theorem Improves.across {w V : Word d} {k : ℕ} (h : Improves m i (w ++ run i s k))
    (hf : Far i V) : Improves m i (w ++ V ++ run i s k) := by
  obtain ⟨j,t,u,hj,hl,he⟩ := h
  refine ⟨j,t,u ++ V,hj,?_,?_⟩
  · simp only [List.length_append] at hl ⊢
    omega
  change Word.eval (((j,t)::u) ++ V) m = _
  rw [Word.eval_append, he, Word.eval_append, Word.eval_append, Word.eval_append,
    mul_assoc, mul_assoc, (hf.commute s k (m := m)).eq]

private theorem improve {u v : Word d} (hij : j.val + 1 = i.val)
    (hv : v.head?.map Prod.fst = some j) (hl : v.length = u.length)
    (he : v.eval m = u.eval m) : Improves m i u := by
  cases v with
  | nil => simp at hv
  | cons a v =>
    obtain ⟨k,s⟩ := a
    have : k = j := by simpa using hv
    subst k
    exact ⟨j,s,v,by omega,hl,he⟩

private theorem run_support (p : Adjacent d) (c : Fin d) (s : ℤˣ) (n : ℕ)
    (h : c = p.first ∨ c = p.second) : (run c s n).SupportedOn p.colors := by
  intro a ha
  have := (List.mem_replicate.mp ha).2
  subst a
  simpa [Adjacent.colors] using h

private theorem support_append (p : Adjacent d) (u v : Word d) :
    Word.SupportedOn (u ++ v) p.colors ↔
      u.SupportedOn p.colors ∧ v.SupportedOn p.colors := by
  simp only [Word.SupportedOn, List.mem_append, forall_and, or_imp]

private theorem run_net (i : Fin d) (s : ℤˣ) (n : ℕ) (j : Fin d) :
    (run i s n).netInventory j = if i = j then n * (s : ℤ) else 0 :=
  Word.netInventory_replicate ..

private theorem run_pair (i : Fin d) (s : ℤˣ) (n : ℕ) (p : Adjacent d) :
    (run i s n).pairInventory p = 0 := Word.pairInventory_replicate ..

/-- Check each adjacent-color identity on the two net counts and pair count. -/
local macro "check_pair " i:ident j:ident h:ident : tactic => `(tactic| (
  let p : Adjacent _ := ⟨$j, by omega⟩
  have he : p.second = $i := Fin.ext $h
  have hf : p.first = $j := rfl
  have hn := p.first_ne_second
  rw [hf,he] at hn
  apply eval_eq_of_pair_inventories p
  · simp only [support_append]; repeat' first | constructor | apply run_support <;> simp [hf,he]
  · simp only [support_append]; repeat' first | constructor | apply run_support <;> simp [hf,he]
  all_goals simp only [Word.pairInventory_append, Word.netInventory_append, run_net,
    run_pair, he, hf, hn, Ne.symm hn, ↓reduceIte, Units.val_neg, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat] <;> ring))

theorem long_same (hij : j.val + 1 = i.val) (s t : ℤˣ) (b : ℕ) :
    Improves m i (run i s 1 ++ run j t (b+2) ++ run i s 1) := by
  apply improve (v := run j t 1 ++ run i s 1 ++ run j t (b) ++ run i s 1 ++ run j t 1) hij
  · rfl
  · simp [run_length]; omega
  check_pair i j hij

theorem opposite_left (hij : j.val + 1 = i.val) (s t : ℤˣ) :
    Improves m i (run i s (2) ++ run j t 1 ++ run i (-s) 1) := by
  apply improve (v := run j (-t) 1 ++ run i s 1 ++ run j t (2)) hij
  · rfl
  · simp [run_length]
  check_pair i j hij

theorem opposite_right (hij : j.val + 1 = i.val) (s t : ℤˣ) :
    Improves m i (run i s 1 ++ run j t 1 ++ run i (-s) (2)) := by
  apply improve (v := run j t (2) ++ run i (-s) 1 ++ run j (-t) 1) hij
  · rfl
  · simp [run_length]
  check_pair i j hij

theorem terminal_return (hij : j.val + 1 = i.val) (s t : ℤˣ) (v : ℤˣ) (b : ℕ) :
    Improves m i (run i s 1 ++ run j t (b) ++ run i (-s) 1 ++ run j v 1) := by
  apply improve (v := run j v 1 ++ run i s 1 ++ run j t (b) ++ run i (-s) 1) hij
  · rfl
  · simp [run_length]; omega
  check_pair i j hij

theorem reversed_y (hij : j.val + 1 = i.val) (s t : ℤˣ) (c : ℕ) :
    Improves m i (run i s 1 ++ run j t 1 ++ run i s (c) ++ run j (-t) 1) := by
  apply improve (v := run j t 1 ++ run i s (c) ++ run j (-t) 1 ++ run i s 1) hij
  · rfl
  · simp [run_length]; omega
  check_pair i j hij

theorem third_same (hij : j.val + 1 = i.val) (s t : ℤˣ) (c : ℕ) :
    Improves m i (run i s 1 ++ run j t 1 ++ run i s (c+1) ++ run j t 1 ++ run i s 1) := by
  apply improve (v := run j t 1 ++ run i s 1 ++ run i s (c+2) ++ run j t 1) hij
  · rfl
  · simp [run_length]
  check_pair i j hij

theorem third_opposite (hij : j.val + 1 = i.val) (s t : ℤˣ) (c : ℕ) :
    Improves m i (run i s 1 ++ run j t 1 ++ run i s (c+1) ++ run j t 1 ++ run i (-s) 1) := by
  apply improve (v := run j (-t) 1 ++ run i s 1 ++ run j t (2) ++ run i s (c) ++ run j t 1) hij
  · rfl
  · simp [run_length]; omega
  check_pair i j hij

end Syllables
end UnitriangularModularDiameter.FixedModulus
