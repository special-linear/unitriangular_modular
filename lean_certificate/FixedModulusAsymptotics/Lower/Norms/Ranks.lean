module

public import FixedModulusAsymptotics.Lower.Norms.Schur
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

namespace Path

open Finset

noncomputable section

set_option maxHeartbeats 600000


variable (p : Data) {n : ℕ} {l : Row} {B : ℝ} {r : ℕ → ℕ}

def Ranks (r : ℕ → ℕ) (l : Row) :=
  ∀ x ∈ l, ∀ y ∈ l, r x < r y ↔ x < y

theorem Ranks.tail {a : ℕ} (h : Ranks r (a::l)) : Ranks r l :=
  fun x hx y hy => h x (by simp [hx]) y (by simp [hy])

theorem Ranks.perm (h : Ranks r l) {k : Row} (hk : k.Perm l) : Ranks r k :=
  fun x hx y hy => h x (hk.mem_iff.mp hx) y (hk.mem_iff.mp hy)

theorem rank_exists (hd : l.Nodup) (hl : l.length = n) :
    ∃ r : ℕ → ℕ, Ranks r l ∧ (l.map r).Perm (List.range n) := by
  induction n generalizing l with
  | zero =>
    simp at hl
    subst l
    exact ⟨id,by simp [Ranks],by simp⟩
  | succ n ih =>
    obtain ⟨c,u,hu,hc,hd',he⟩ := largest hl hd
    obtain ⟨r,hr,hp⟩ := ih hd' hu
    have hh (x : ℕ) (hx : x ∈ u) : r x < n :=
      List.mem_range.mp (hp.mem_iff.mp (List.mem_map_of_mem hx))
    let g (x : ℕ) := if x = c then n else r x
    have hg (x : ℕ) (hx : x ∈ u) : g x = r x := by simp [g,(hc _ hx).ne]
    refine ⟨g,?_,(he.map g).trans ?_⟩
    · apply Ranks.perm _ he
      intro x hx y hy
      rcases List.mem_cons.mp hx with ex|hxu <;> rcases List.mem_cons.mp hy with ey|hyu
      · rw [ex,ey]; simp
      · rw [ex,hg _ hyu]; simp [g,(hh _ hyu).not_gt,(hc _ hyu).not_gt]
      · rw [ey,hg _ hxu]; simp [g,hh _ hxu,hc _ hxu]
      rw [hg _ hxu,hg _ hyu]; exact hr _ hxu _ hyu
    rw [List.map_cons,show g c = n by simp [g],List.map_congr_left hg,List.range_succ]
    exact (hp.cons n).trans (List.perm_append_comm (l₁ := [n]))

theorem J_map (f : V) (hr : Ranks r l) (hl : l.length = n) :
    J p n (fun k => f (k.map r)) l = J p n f (l.map r) := by
  induction n using Nat.strong_induction_on generalizing l f with
  | ind n ih =>
    match n,l with
    | 0,_ | 1,_ => rfl
    | _+2,[] | _+2,[_] => simp at hl
    | n+2,x::y::u =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [J_step,List.map_cons,List.map_cons,J_step]
      have hxy := hr x (by simp) y (by simp)
      have ht := ih (n+1) (by omega) (fun k => f (r x::k)) hr.tail (by simp [hl])
      have hu := ih n (by omega) (fun k => X p f (r x::r y::k)) hr.tail.tail hl
      simp only [X_apply,List.map_cons,hxy] at hu ⊢
      exact congrArg₂ (· - ·) ht hu

theorem Jt_map (f : V) (hr : Ranks r l) (hl : l.length = n) :
    Jt p n (fun k => f (k.map r)) l = Jt p n f (l.map r) := by
  induction n using Nat.strong_induction_on generalizing l f with
  | ind n ih =>
    match n,l with
    | 0,_ | 1,_ => rfl
    | _+2,[] | _+2,[_] => simp at hl
    | n+2,x::y::u =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      have hxy := hr x (by simp) y (by simp)
      have ht := ih (n+1) (by omega) (fun k => f (r x::k)) hr.tail (by simp [hl])
      have hu := fun a b => ih n (by omega) (fun k => f (a::b::k)) hr.tail.tail hl
      simp only [Jt,LinearMap.sub_apply,Pi.sub_apply,LinearMap.comp_apply,tail_cons,
        List.map_cons,Xt_apply,hxy,shift]
      simp only [List.map_cons] at ht
      rw [hu,hu]
      exact congrArg (· - _) ht

theorem initial_bound (hB : 0 ≤ B) (a v : V)
    (h : Witness p n (List.range n) B a v) : Bound n (T p n) B := by
  intro l hl hd f
  obtain ⟨r,hr,hp⟩ := rank_exists hd hl
  apply schur p hl hd hB (fun k => a (k.map r)) (fun k => v (k.map r)) _ f
  intro k hk
  rw [J_map p _ (hr.perm hk) (hk.length_eq.trans hl),
    Jt_map p _ (hr.perm hk) (hk.length_eq.trans hl)]
  exact h _ ((hk.map r).trans hp)

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
