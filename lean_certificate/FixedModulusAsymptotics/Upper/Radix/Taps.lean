module

public import FixedModulusAsymptotics.Upper.Radix.Line
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false


namespace Radix

open Paths


namespace Lift

open Binary

variable {m : ℕ}
local notation "Z" => ZMod m

variable {b : ℕ}

abbrev Vec (b : ℕ) := Fin b → ℤ
abbrev Dig (b : ℕ) := Fin b → R
abbrev Letter (b : ℕ) := Fin b × ℤˣ

def prev {α : Type} (s : α) (x : Fin b → α) (i : Fin b) :=
  if h : 0 < i.val then x ⟨i.val-1,by omega⟩ else s

def act {α : Type} [Ring α] (a : Letter b) (s : α) (x : Fin b → α) (i : Fin b) :=
  if i = a.1 then x i + ((a.2:ℤ):α) * prev s x i else x i

def run {α : Type} [Ring α] (w : Word b) (s : α) (x : Fin b → α) :=
  w.foldl (fun u a => act a s u) x

theorem undo {α : Type} [Ring α] (w : Word b) (s : α) (x : Fin b → α) :
    run w.inverse s (run w s x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have h : prev s (act a s x) a.1 = prev s x a.1 := by
      unfold prev
      split
      · simp only [act]; split <;> first | rfl | simp [Fin.ext_iff] at *; omega
      rfl
    have e : Word.inverse (a::w) = Word.inverse w ++ [(a.1,-a.2)] := by
      simp [Word.inverse]
    rw [e]
    change run (Word.inverse w ++ _) s (run w s (act a s x)) = _
    unfold run at *
    rw [List.foldl_append,ih]
    change act (a.1,-a.2) s (act a s x) = x
    funext j
    by_cases hj : j = a.1
    · subst j
      rw [act]
      simp only [↓reduceIte,h,Units.val_neg,Int.cast_neg,neg_mul]
      simp [act]
    simp [act,hj]

theorem redo {α : Type} [Ring α] (w : Word b) (s : α) (x : Fin b → α) :
    run w s (run w.inverse s x) = x := by
  have hh : w.inverse.inverse = w := by simp [Word.inverse,List.map_map,Function.comp_def]
  simpa only [hh] using undo w.inverse s x

def embed (q : Z) (x : Vec b) : Fin b → Z := fun i => x i * q

theorem scale (w : Word b) (s : ℤ) (x : Vec b) (q : Z) :
    run w ((s:Z)*q) (embed q x) = embed q (run w s x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have e : act a ((s:Z)*q) (embed q x) = embed q (act a s x) := by
      funext i
      unfold embed act prev
      split_ifs <;> push_cast <;> ring
    change run w _ (act a _ _) = embed q (run w _ (act a _ _))
    rw [e,ih]

theorem touch (s : Z) (x : Fin b → Z) (i : Fin b) (u : ℤˣ) :
    Steps (s::List.ofFn x) (s::List.ofFn (act (i,u) s x)) 1 := by
  induction b generalizing s with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    cases i using Fin.cases with
    | zero =>
      have he : (fun j : Fin b => act (0,u) s x j.succ) = fun j => x j.succ := by
        funext j; simp [act]
      have hu : (u:ℤ).natAbs = 1 := by rcases Int.units_eq_one_or u with rfl|rfl <;> simp
      rw [he]
      simpa [act,prev,hu] using (Steps.tap s (x 0) u).after (List.ofFn fun j : Fin b => x j.succ)
    | succ i =>
      have he : (fun j : Fin b => act (i.succ,u) s x j.succ) =
          act (i,u) (x 0) (fun j : Fin b => x j.succ) := by
        funext j
        simp [act,prev]
        split_ifs with hj hk
        · congr 2; exact congrArg x (Fin.ext (by simp; omega))
        · congr 2; exact congrArg x (Fin.ext (by simp; omega))
        · rfl
      rw [he,show act (i.succ,u) s x 0 = x 0 by simp [act,Fin.ext_iff]]
      exact (ih (x 0) _ i).cons s

theorem execute (w : Word b) (s : Z) (x : Fin b → Z) :
    Steps (s::List.ofFn x) (s::List.ofFn (run w s x)) w.length := by
  induction w generalizing x with
  | nil => exact .refl _
  | cons a w ih =>
    rw [List.length_cons,add_comm]
    exact (touch s x a.1 a.2).trans (ih _)


end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
