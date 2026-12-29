module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.TripleMatch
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

namespace Ternary

namespace Conflict

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three Pending

variable {f : Read} {B : Columns} {i j n n' : ℕ} {l l' : List Col}
  {s t : Sum} {c c' : ℚ} {q : Q} {p : Last ℕ} {z : Col}


def Done (f : Read) (B : Columns) (i : ℕ) (l : List Col) (n : ℕ) (c : ℚ) (s : Sum) :=
  ∃ r, ready f r ∧ Pack f B i l r s n c false

def Closed (f : Read) (B : Columns) (i : ℕ) (l : List Col) (n : ℕ) (c : ℚ) :=
  ∀ s, ready f s → Done f B i l n c s

def Accept (f : Read) (B : Columns) (i : ℕ) (l : List Col) (n : ℕ) (c : ℚ) :=
  ∀ {s t : Sum} {l' : List Col} {n' : ℕ} {c' : ℚ}, ready f s →
    Pack f B (i+l.length) l' s t n' c' true → Done f B i (l++l') (n+n') (c+c') t

/-- At a nonadjacent match end the following S is left open.
The second clause is used when switching to an adjacent match. -/
def Flex (f : Read) (B : Columns) (i : ℕ) (l : List Col) (n : ℕ) (c : ℚ) :=
  Accept f B i l n c ∧
  (Closed f B i l n c ∨ ∃ l' z k, l = l'++[z] ∧ n = k+1 ∧ f z ≠ 0 ∧
    Closed f B i l' k (c-beta))

def Seen (f : Read) (B : Columns) (j : ℕ) (q : Q) (s : Sum) :=
  test B j q (f s.H) s.Y

def endCost (B : Columns) (j : ℕ) (q : Q) (c : ℚ) :=
  c + beta * (graph B).adjacent j q

def Edge (f : Read) (B : Columns) (i : ℕ) (l : List Col) (n : ℕ) (c : ℚ) :=
  ∃ l' z k, l = l'++[z] ∧ n = k+1 ∧ f z ≠ 0 ∧ Accept f B i l' k (c-(1-beta))

/-- The extra alternatives at a pending endpoint allow a match,
an automatic adjacent match and a promotion into a zero gap. -/
structure Prefix (f : Read) (B : Columns) (i : ℕ) (l : List Col) (n : ℕ) (c : ℚ)
    (q : Q) : Prop where
  valid : Valid q (i+l.length)
  plan : Flex f B i l n (endCost B (i+l.length) q c)
  reset : q ≠ none → Closed f B i l n (endCost B (i+l.length) q c)
  test : ∀ s, ready f s → Seen f B (i+l.length) q s →
    Done f B i l n (endCost B (i+l.length) q c-(1-beta)) s
  near : ∀ p, q = some p → p.loc+1 = i+l.length → Edge f B i l n c
  scoredGap : ∀ s, ready f s → Seen f B (i+l.length+1) q s →
    Done f B i (l++[0]) n (c-(1-beta)) s
  gap : ∀ s, ready f s → Done f B i (l++[0]) n c s

theorem Done.mono (h : Done f B i l n c s) (hc : c ≤ c') : Done f B i l n c' s := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,h.mono f B hc⟩

theorem Done.thenPack {k : Bool} (h : Done f B i l n c s)
    (hh : Pack f B (i+l.length) l' s t n' c' k) :
    Done f B i (l++l') (n+n') (c+c') t := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,h.append f B hh⟩

theorem Closed.accept (h : Closed f B i l n c) : Accept f B i l n c := by
  intro s t l' n' c' hs hp
  exact (h s hs).thenPack hp

theorem Closed.flex (h : Closed f B i l n c) : Flex f B i l n c :=
  ⟨h.accept,.inl h⟩

theorem Closed.nothing (h : Closed f B i l n c) : Prefix f B i l n c none := by
  have he : endCost B (i+l.length) none c = c := by simp [endCost,Graph.adjacent]
  constructor
  · simp [Valid]
  · rw [he]; exact h.flex
  · intro hn; exact (hn rfl).elim
  · simp [Seen,test]
  · simp
  · simp [Seen,test]
  intro s hs
  obtain ⟨v,hv,hx⟩ := clean (s.Y (i+l.length))
  have hr : ready f (step B (i+l.length) 0 s v) := by simpa [ready,step] using hs
  simpa using (h _ hr).thenPack (hole f B _ _ v hv hs hx)

theorem init (f : Read) (B : Columns) (i : ℕ) : Prefix f B i [] 0 0 none :=
  Closed.nothing (fun s hs => ⟨s,hs,empty f B i s⟩)

theorem Flex.duo (h : Flex f B i l n c) (hz : f z ≠ 0) {u : Col} (hu : f u ≠ 0) :
    Closed f B i (l++[z,u]) (n+2) (c+1) := by
  intro s hs
  obtain ⟨r,hr,hd⟩ := together f B (i+l.length) z u s hs hz hu
  exact h.1 hr (hd.pair f B)

theorem Edge.pair (h : Edge f B i l n c) (hz : f z ≠ 0) :
    Closed f B i (l++[z]) (n+1) (c+beta) := by
  obtain ⟨l',u,k,rfl,rfl,hu,h⟩ := h
  intro s hs
  obtain ⟨r,hr,hd⟩ := together f B (i+l'.length) u z s hs hu hz
  simpa only [Nat.cast_one,List.append_assoc,List.cons_append,List.nil_append,
    show c-(1-beta)+1 = c+beta by ring] using h hr (hd.pair f B)

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
