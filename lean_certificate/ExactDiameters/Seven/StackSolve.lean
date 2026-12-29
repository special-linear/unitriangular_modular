module

public import ExactDiameters.Seven.StackCoordinates

/-! # Combining short products with a second layer of lifts -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

variable {q t cap budget radius target : ℕ} {ps : Table q} {g : E q} {f k : Solver q}
    {xs : Option (Extra q)} {ys : Extra q} {keys : List ℕ}

noncomputable abbrev cost (g : E q) := (model q).len g

theorem cost_mirror (b : E q) : cost (mirror b) = cost b := (model q).len_mirror _
theorem cost_inv (b : E q) : cost (inv b) = cost b := (model q).len_inv _

def Bound (f : Solver q) := ∀ d b, f d b = true → FoldedSix.len b ≤ d

def Ceiling (q cap : ℕ) := ∀ b : FoldedSix.E q, FoldedSix.len b ≤ cap

def Prepared (xs : Option (Extra q)) (radius : ℕ) :=
  ∀ ys, xs = some ys → ys = options (ops q) radius

theorem attempt_sound (hc : Ceiling q cap) (hf : Bound f) {u : Cut 5 (E q)}
    (hu : cost u.clear ≤ u.cost) (h : attempt f cap budget g u = true) : cost g ≤ budget := by
  simp only [attempt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have he : cost g ≤ cost u.clear + cost (mul u.clear g) := (model q).enc.undo_le _ _
  have hb : cost (mul u.clear g) ≤ FoldedSix.len (leadingSix (mul u.clear g)) := leading_le h.1
  rcases h.2 with h|⟨hl,h⟩
  · have := hc (leadingSix (mul u.clear g))
    omega
  · have := hf _ _ h
    omega

theorem strip_sound (hc : Ceiling q cap) (hf : Bound f) (hp : ps = plans (ops q) radius)
    (hx : Prepared xs radius) (h : strip ps xs f cap budget g = true) :
    cost g ≤ budget := by
  simp only [strip.eq_def,Bool.or_eq_true] at h
  rcases h with h|h
  · exact attempt_sound hc hf (u := ⟨_,_⟩) ((model q).plan_cost hp _).2 h
  cases xs with
  | none => simp at h
  | some ys =>
    change (atV ys (col g)).any (attempt f cap budget g) = true at h
    obtain ⟨u,hu,hh⟩ := List.any_eq_true.mp h
    exact attempt_sound hc hf ((model q).cut_cost (hx ys rfl) (col_lt g) hu) hh

theorem ends_sound (hc : Ceiling q cap) (hf : Bound f) (hp : ps = plans (ops q) radius)
    (hx : Prepared xs radius) (h : checkEnds ps xs f cap budget g = true) :
    cost g ≤ budget := by
  simp only [checkEnds,Bool.or_eq_true] at h
  rcases h with (h|h|h)|h <;>
    simpa only [cost_inv,cost_mirror] using strip_sound hc hf hp hx h

theorem hunt_sound (hc : Ceiling q cap) (hf : Bound f) (hp : ps = plans (ops q) radius)
    (hx : Prepared xs radius) {d : ℕ} (h : hunt ps xs f cap budget g d = true) :
    cost g ≤ budget := by
  induction d generalizing g budget with
  | zero => rw [hunt] at h; exact ends_sound hc hf hp hx h
  | succ d ih =>
    rw [hunt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    rcases h with h|⟨hb,h|h⟩
    · exact ends_sound hc hf hp hx h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have he : cost g ≤ cost (move g i) + 1 := (model q).enc.move_back _ _
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have he : cost (mirror g) ≤ cost (move (mirror g) i) + 1 := (model q).enc.move_back _ _
      rw [cost_mirror] at he
      omega

def Recognizes (target : ℕ) (keys : List ℕ) (accept : E q → Bool) :=
  ∀ g, target ≤ cost g → accept g = true → (model q).Named keys g

theorem finish_sound (hc : Ceiling q cap) (hf : Bound f) (hk : Bound k)
    (hp : ps = plans (ops q) radius) (hy : ys = options (ops q) radius) (ht : 0 < target) :
    Recognizes target keys (finish ps ys f k cap target keys) := by
  have hn : Prepared (q := q) none radius := by intro _ h; contradiction
  have hs : Prepared (some ys) radius := fun _ h => (Option.some.inj h).symm.trans hy
  intro b hb h
  have fail (hl : cost b ≤ target-1) : (model q).Named keys b := by omega
  simp only [finish,Bool.or_eq_true] at h
  rcases h with (((((h|h)|h)|h)|h)|h)|h
  · exact fail (ends_sound hc hf hp hn h)
  · exact fail (ends_sound hc hf hp hs h)
  · exact fail (hunt_sound hc hf hp hn h)
  · exact (model q).exceptional_named h
  all_goals exact fail (hunt_sound hc hk hp hs h)

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
