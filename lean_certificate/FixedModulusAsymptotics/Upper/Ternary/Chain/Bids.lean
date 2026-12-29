module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Initial
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Chain

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Conflict Pending.Graph

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {F G : Ω → Read} {Z : Columns}
  {j : ℕ} {r : List ℕ} {p q : ℚ} {P Q : Ω → ℚ → Prop}


def agrees (F G : Ω → Read) (Z : Columns) (i : ℕ) (u v : Ω) :=
  F u (Z i) = F v (Z i) ∧ G u (Z i) = G v (Z i)

def free (F G : Ω → Read) (Z : Columns) (l : List ℕ) :=
  ∀ j ∈ l, ∃ e : Ω ≃ Ω, (∀ a, F (e a) (Z j) = F a (Z j)+1) ∧
    (∀ a, G (e a) (Z j) = G a (Z j)) ∧ ∀ i ∈ l, i ≠ j → ∀ a, agrees F G Z i (e a) a

def iid (F G : Ω → Read) (Z : Columns) (l : List ℕ) :=
  free F G Z l ∧ free G F Z l

omit [Fintype Ω] [Nonempty Ω] in
theorem iid.tail (h : iid F G Z (j::r)) : iid F G Z r := by
  constructor
  · intro i hi
    obtain ⟨e,he,hg,ha⟩ := h.1 i (by simp [hi])
    exact ⟨e,he,hg,fun k hk => ha k (by simp [hk])⟩
  intro i hi
  obtain ⟨e,he,hg,ha⟩ := h.2 i (by simp [hi])
  exact ⟨e,he,hg,fun k hk => ha k (by simp [hk])⟩

def Bid (F G : Ω → Read) (Z : Columns) (r : List ℕ) (p : ℚ) (P : Ω → ℚ → Prop) :=
  ∃ price : Ω → ℚ,
    (∀ u v, (∀ i ∈ r, agrees F G Z i u v) → price u = price v) ∧
    avg price ≤ p ∧ (∀ u, P u (price u))

theorem Bid.constant (hp : ∀ u, P u p) : Bid F G Z r p P :=
  ⟨fun _ => p,fun _ _ _ => rfl,(avg_const _).le,hp⟩

theorem Bid.move (h : Bid F G Z r p P) (t : ℚ) (ht : t+p ≤ q)
    (hh : ∀ u k, P u k → Q u (t+k)) : Bid F G Z r q Q := by
  obtain ⟨f,hs,ha,hf⟩ := h
  exact ⟨fun u => t+f u,fun u v he => by dsimp only; rw [hs u v he],
    by rw [avg_add,avg_const]; linarith,fun u => hh _ _ (hf u)⟩

theorem Bid.le (h : Bid F G Z r p P) (ht : p ≤ q) : Bid F G Z r q P :=
  h.move 0 (by simpa) (fun u k hk => by simpa)

omit [Nonempty Ω] in
theorem mean3_avg (f : R → Ω → ℚ) :
    avg (fun u => mean3 (fun b => f b u)) = mean3 (fun b => avg (f b)) := by
  simp [mean3,avg,sum_add_distrib,← sum_div]; ring

theorem mean3_le {f g : R → ℚ} (h : ∀ b, f b ≤ g b) : mean3 f ≤ mean3 g := by
  unfold mean3; linarith [h 0,h 1,h (-1)]

omit [Nonempty Ω] in
theorem spread (F G : Ω → Read) (Z : Columns) (j : ℕ) (r : List ℕ)
    (h : free F G Z (j::r)) (hj : j ∉ r)
    (v : R → Ω → ℚ) (hv : ∀ b u a, G u (Z j) = G a (Z j) →
      (∀ i ∈ r, agrees F G Z i u a) → v b u = v b a) :
    avg (fun u => v (F u (Z j)) u) = mean3 (fun b => avg (v b)) := by
  obtain ⟨e,he,hg,ha⟩ := h j (by simp)
  have hc : ∀ u, (fun b => v b (e u)) = (fun b => v b u) := by
    intro u; funext b
    exact hv b _ _ (hg u) (fun i hi => ha i (by simp [hi]) (by rintro rfl; contradiction) u)
  exact (avg_cycle (fun u b => v b u) (fun u => F u (Z j)) (fun v b => v b) e hc he).trans
    (mean3_avg v)

omit [Nonempty Ω] in
theorem Bid.draw (h : iid F G Z (j::r)) (hj : j ∉ r) (p : R → R → ℚ)
    (hp : ∀ x y, Bid F G Z r (p x y)
      (fun u k => F u (Z j) = x → G u (Z j) = y → P u k)) :
    Bid F G Z (j::r) (draw9 p) P := by
  unfold Bid at hp
  choose v hs ha hv using hp
  refine ⟨fun u => v (F u (Z j)) (G u (Z j)) u,?_,?_,fun u => hv _ _ _ rfl rfl⟩
  · intro a b hab
    obtain ⟨h1,h2⟩ := hab j (by simp)
    dsimp only; rw [h1,h2]
    exact hs _ _ a b (fun i hi => hab _ (by simp [hi]))
  rw [spread F G Z j r h.1 hj (fun x u => v x (G u (Z j)) u)
    (by intro b u a he hh; rw [he]; exact hs _ _ _ _ hh)]
  apply mean3_le
  intro x
  rw [spread G F Z j r h.2 hj (v x) (by
    intro b u a _ hh; exact hs _ _ _ _ (fun i hi => (hh _ hi).symm))]
  exact mean3_le (ha x)

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
