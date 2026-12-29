module

public import FixedModulusAsymptotics.Lower.Counting.Fibers
public import FixedModulusDiameter.Classification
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

namespace Traces

open Pivots Finset


variable {d m : ℕ}


open Syllables

abbrev Label (m : ℕ) := Fin (m-1)
abbrev Piece (d m : ℕ) := Fin d × Label m
abbrev Script (d m : ℕ) := List (Piece d m)

def len (a : Label m) := min (a.val+1) (m-(a.val+1))
def cost (l : Script d m) := (l.map (fun b => len (m := m) b.2)).sum

def eval (l : Script d m) := (l.map fun a => generator m a.1 ^ (a.2.val+1)).prod

def scan (σ : State (d+1)) (l : Script d m) :=
  l.foldl (fun τ a => greedy a.1 τ) σ

def allowed (i : Option (Fin d)) (j : Fin d) : Prop :=
  ∀ a, i = some a → a.val ≤ j.val+1 ∧ a ≠ j

instance (i : Option (Fin d)) (j : Fin d) : Decidable (allowed i j) := by
  unfold allowed; infer_instance

def valid (i : Option (Fin d)) : Script d m → Prop
  | [] => True
  | b::l => allowed i b.1 ∧ valid (some b.1) l

theorem inverse_eval (w : Word d) (m : ℕ) :
    w.inverse.eval m = (w.eval m)⁻¹ := by
  induction w with
  | nil => simp [Word.inverse,Word.eval]
  | cons a w ih =>
    rw [show Word.inverse (a::w) = Word.inverse w ++ [(a.1,-a.2)] by simp [Word.inverse],
      Word.eval_append,ih]
    simp [Word.eval]

def read (σ : State (d+1)) (w : Word d) :=
  w.foldl (fun τ a => greedy a.1 τ) σ

theorem inverse_play (w : Word d) :
    play (w.inverse.map Prod.fst) = read id w := by
  have he (l : List (Fin d)) : play l = l.foldr greedy id := by
    induction l <;> simp_all only [play,List.foldr_nil,List.foldr_cons]
  rw [he]
  simp [Word.inverse,read,List.foldl_map,List.foldr_reverse,Function.comp_def]

theorem start_run (x : Fin d × ℤˣ) (w : Word d) :
    ∃ k : ℕ, ∃ u : Word d, List.replicate k x ++ u = w ∧ u.head? ≠ some x := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons b w ih =>
    by_cases h : b = x
    · obtain ⟨k,u,he,hu⟩ := ih
      exact ⟨k+1,u,by simp [List.replicate_succ,h,he],hu⟩
    exact ⟨0,b::w,rfl,by simp [h]⟩

theorem power (i : Fin d) (k : ℕ) :
    generator m i ^ k = generator m i ^ (k%m) := by
  let r : Root d := ⟨(i.castSucc,i.succ),by simp [Fin.lt_def]⟩
  have he (t : ℕ) : generator m i ^ t = rootElement r (t:ZMod m) := by
    rw [← Int.cast_natCast,rootElement_one_zpow,zpow_natCast]; rfl
  rw [he,he,ZMod.natCast_mod]

theorem reduce_run [NeZero m] (i : Fin d) (s : ℤˣ) (k : ℕ) :
    ∃ a : ℕ, a < m ∧ min a (m-a) ≤ k ∧
      (Syllables.run i s k).eval m = generator m i ^ a := by
  have hh : (run i s k).eval m = (generator m i ^ (s:ℤ)) ^ k := by
    simp [run,Word.eval]
  rw [hh]
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact ⟨k%m,Nat.mod_lt _ (NeZero.pos _),(min_le_left _ _).trans (Nat.mod_le _ _),
      by simpa using power (m := m) i k⟩
  have h := power (m := m) i k
  simp only [Units.val_neg,Units.val_one,zpow_neg,zpow_one,inv_pow,h]
  by_cases h0 : k%m = 0
  · exact ⟨0,NeZero.pos _,by simp,by simp [h0]⟩
  have hl := Nat.mod_lt k (NeZero.pos m)
  refine ⟨m-k%m,by omega,by have := Nat.mod_le k m; omega,?_⟩
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add,Nat.add_sub_of_le hl.le,power i m,Nat.mod_self,pow_zero]


theorem compress [NeZero m] (w : Word d) (h : Admissible m w) (i : Option (Fin d))
    (hi : ∀ a u, w = a::u → allowed i a.1) :
    ∃ l : Script d m, valid i l ∧ eval l = w.eval m ∧ cost l ≤ w.length ∧
      ∀ σ, scan σ l = read σ w := by
  cases w with
  | nil => exact ⟨[],trivial,rfl,by simp [cost],fun _ => rfl⟩
  | cons a w =>
    obtain ⟨j,s⟩ := a
    obtain ⟨k,u,hu,hn⟩ := start_run (j,s) w
    have he : (j,s)::w = run j s (k+1) ++ u := by rw [run_succ]; simp [run,hu]
    have hi' := hi _ _ rfl
    rw [he] at h ⊢
    obtain ⟨a,ha,hl,hv⟩ := reduce_run (m := m) j s (k+1)
    have hpos : a ≠ 0 := by
      intro h0
      have hh := (h u (by rw [Word.eval_append,hv,h0,pow_zero,one_mul])).1
      simp only [List.length_append,run_length] at hh
      omega
    have ht : Admissible m ((j,s)::u) := by
      rw [run_add,List.append_assoc] at h
      exact h.append.2
    have hj : ∀ a v, u = a::v → allowed (some j) a.1 := by
      rintro ⟨b,t⟩ v rfl i hi
      obtain rfl := Option.some.inj hi
      refine ⟨Admissible.descent ht,?_⟩
      intro hji
      change j = b at hji
      subst b
      rcases signs s t with rfl|rfl
      · exact hn rfl
      exact no_inverse j s (Admissible.append (u := [(j,s),(j,-s)]) (v := v) ht).1
    obtain ⟨l,hl',hv',hc,hs⟩ := compress u h.append.2 (some j) hj
    let b : Label m := ⟨a-1,by omega⟩
    have hb : b.val+1 = a := by simp [b]; omega
    refine ⟨(j,b)::l,⟨hi',hl'⟩,?_,?_,?_⟩
    · rw [Word.eval_append,hv,← hv']
      change generator m j ^ (b.val+1) * eval l = _
      rw [hb]
    · simp only [cost,List.map_cons,List.sum_cons,len,hb,List.length_append,run_length]
      simp only [cost,len] at hc
      omega
    intro σ
    change scan (greedy j σ) l = _
    rw [hs,read,read,List.foldl_append]
    have hrep : read σ (run j s (k+1)) = greedy j σ := by
      clear * - j s σ k
      induction k generalizing σ with
      | zero => rfl
      | succ k ih =>
        rw [run_succ]
        exact (ih (greedy j σ)).trans (greedy_idem j σ)
    unfold read at hrep
    rw [hrep]
termination_by w.length
decreasing_by
  subst_vars
  simp only [List.length_cons,List.length_append,List.length_replicate]
  omega

end Traces

end UnitriangularModularDiameter.FixedModulus
