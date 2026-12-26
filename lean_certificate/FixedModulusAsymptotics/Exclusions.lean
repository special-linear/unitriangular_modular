module

public import FixedModulusDiameter.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Six additional local exclusions for shortest words -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Syllables.Refined

variable {d m N : ℕ} {i j k : Fin d} {s t r : ℤˣ}

private theorem better {u v : Word d} (hj : j < i)
    (hv : v.head?.map Prod.fst = some j) (hl : v.length = u.length)
    (he : v.eval m = u.eval m) : Improves m i u := by
  cases v with
  | nil => simp at hv
  | cons a v =>
    obtain ⟨k,s⟩ := a
    have : k = j := by simpa using hv
    subst k
    exact ⟨j,s,v,hj,hl,he⟩

set_option maxHeartbeats 1000000

private theorem update (w : Word d) (i : Fin d) (s : ℤˣ) (l : ℕ) (u v : Fin (d+1)) :
    matrix (Word.eval (w ++ run i s l) m) u v =
    matrix (w.eval m) u v + if v = i.succ then
      (l : ZMod m) * ((s : ℤ) : ZMod m) * matrix (w.eval m) u i.castSucc else 0 := by
  let a : Root d := ⟨(i.castSucc,i.succ), by simp [Fin.lt_def]⟩
  have he : Word.eval (run i s l) m = rootElement a ((l : ZMod m) * ((s : ℤ) : ZMod m)) := by
    rw [← Int.cast_natCast, ← Int.cast_mul, rootElement_one_zpow, mul_comm, zpow_mul]
    simp [Word.eval, run, generator, a]
  rw [Word.eval_append, he]
  change (matrix (w.eval m) * Matrix.transvection i.castSucc i.succ ((l : ZMod m) * ((s : ℤ) : ZMod m))) u v = _
  split
  · subst v; rw [Matrix.mul_transvection_apply_same]
  · rename_i h; rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ h, add_zero]

private theorem begin_eval (u v : Word d)
    (h : ∀ a b, matrix (Word.eval ([] ++ u) m) a b = matrix (Word.eval ([] ++ v) m) a b) :
    u.eval m = v.eval m := by
  apply Subtype.ext
  apply Units.ext
  exact funext fun a => funext fun b => h a b

local macro "check_three " i:ident j:ident k:ident : tactic => `(tactic| (
  apply begin_eval
  intro a b
  have e : ($i).castSucc = ($j).succ := Fin.ext (by simp; omega)
  have f : ($j).castSucc = ($k).succ := Fin.ext (by simp; omega)
  have h₁ : ($j).succ ≠ ($i).succ := by simp [Fin.ext_iff]; omega
  have h₂ : ($k).succ ≠ ($i).succ := by simp [Fin.ext_iff]; omega
  have h₃ : ($k).succ ≠ ($j).succ := by simp [Fin.ext_iff]; omega
  have h₄ : ($k).castSucc ≠ ($i).succ := by simp [Fin.ext_iff]; omega
  have h₅ : ($k).castSucc ≠ ($j).succ := by simp [Fin.ext_iff]; omega
  have h₆ : ($k).castSucc ≠ ($k).succ := by simp [Fin.ext_iff] <;> omega
  simp only [← List.append_assoc, update, e, f, h₁, h₂, h₃, h₄, h₅, h₆,
    Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, ↓reduceIte, Units.val_neg, Int.cast_neg,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  split_ifs <;> ring))

local macro "check_two " i:ident j:ident : tactic => `(tactic| (
  apply begin_eval
  intro a b
  have e : ($i).castSucc = ($j).succ := Fin.ext (by simp; omega)
  have h₁ : ($j).succ ≠ ($i).succ := by simp [Fin.ext_iff]; omega
  have h₂ : ($j).castSucc ≠ ($i).succ := by simp [Fin.ext_iff]; omega
  have h₃ : ($j).castSucc ≠ ($j).succ := by simp [Fin.ext_iff] <;> omega
  simp only [← List.append_assoc, update, e, h₁, h₂, h₃, Ne.symm h₁, ↓reduceIte,
    Units.val_neg, Int.cast_neg, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  split_ifs <;> ring))

theorem aZ (hj : j.val+1 = i.val) (hk : k.val+1 = j.val) (s t r : ℤˣ) :
    Improves m i (run i s 1 ++ run j t 1 ++ run k r 1 ++ run i s 1 ++ run j (-t) 1 ++ run k r 1) := by
  apply better (v := run k r 1 ++ run j t 1 ++ run k r 1 ++ run i s 1 ++ run j (-t) 1 ++ run i s 1)
    (j := k) (by omega) rfl (by simp only [List.length_append,run_length])
  check_three i j k

theorem aX (hj : j.val+1 = i.val) (hk : k.val+1 = j.val) (s t r : ℤˣ) :
    Improves m i (run i s 1 ++ run j t 1 ++ run k r 1 ++ run i s 1 ++ run j (-t) 1 ++ run i (-s) 1) := by
  apply better (v := run k r 1 ++ run j t 1 ++ run k r 1 ++ run i s 1 ++ run j (-t) 1 ++ run k (-r) 1)
    (j := k) (by omega) rfl (by simp only [List.length_append,run_length])
  check_three i j k

theorem bcZ (hj : j.val+1 = i.val) (hk : k.val+1 = j.val) (s t r : ℤˣ) (v : ℤˣ) (b e : ℕ) :
    Improves m i (run i s 1 ++ run j t b ++ run k r 1 ++ run i (-s) 1 ++ run j v e ++ run k (-r) 1) := by
  apply better (v := run k r 1 ++ run j v e ++ run k (-r) 1 ++ run i s 1 ++ run j t b ++ run i (-s) 1)
    (j := k) (by omega) rfl (by simp only [List.length_append,run_length]; omega)
  check_three i j k

theorem bcX (hj : j.val+1 = i.val) (hk : k.val+1 = j.val) (s t r : ℤˣ) (v : ℤˣ) (b e : ℕ) :
    Improves m i (run i s 1 ++ run j t b ++ run k r 1 ++ run i (-s) 1 ++ run j v e ++ run i s 1) := by
  apply better (v := run k r 1 ++ run j v e ++ run k (-r) 1 ++ run i s 1 ++ run j t b ++ run k r 1)
    (j := k) (by omega) rfl (by simp only [List.length_append,run_length]; omega)
  check_three i j k

theorem bX (hj : j.val+1 = i.val) (hk : k.val+1 = j.val) (s t r : ℤˣ) :
    Improves m i (run i s 1 ++ run j t 1 ++ run k r 1 ++ run i (-s) 1 ++ run j (-t) 1 ++ run i (-s) 1) := by
  apply better (v := run k (-r) 1 ++ run j t 1 ++ run k r 1 ++ run i (-s) 1 ++ run j (-t) 1 ++ run k r 1)
    (j := k) (by omega) rfl (by simp only [List.length_append,run_length])
  check_three i j k

theorem cY (hj : j.val+1 = i.val) (s t : ℤˣ) (b c : ℕ) :
    Improves m i (run i s 1 ++ run j t (b+2) ++ run i (-s) (c+2) ++ run j t 1) := by
  apply better (v := run j t 1 ++ run i s 1 ++ run j t (b+1) ++ run i (-s) (c+1) ++ run j t 1 ++ run i (-s) 1)
    (j := j) (by omega) rfl (by simp only [List.length_append,run_length]; omega)
  check_two i j

end Syllables.Refined

end UnitriangularModularDiameter.FixedModulus
