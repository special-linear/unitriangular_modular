module

public import ExactDiameters.Frames.Reduction.FrameFit

/-! # Word length bounds for two successive column reductions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {w : Paths (k+1) q F} {f a : Solver E}

def Bound (f : Solver E) := ∀ d b, f d b = true → M.len b ≤ d

def Ceiling (cap : ℕ) := ∀ b, M.len b ≤ cap

def Recognizes (target : ℕ) (keys : List ℕ) (accept : F → Bool) :=
  ∀ g, High target (N.decode g) → accept g = true → N.Named keys g

theorem strip_sound (hr : Fits M N r) (hu : Agrees z u) (hw : Realized N w)
    (hc : Ceiling M cap) (hf : Bound M f) (h : strip z u r w f cap budget g = true) :
    N.len g ≤ budget := by
  obtain ⟨v,hv,he⟩ := List.any_eq_true.mp h
  obtain ⟨hl,hz⟩ := hw g v hv
  have ha : N.len g ≤ N.len v.clear + N.len (z.mul v.clear g) := N.enc.undo_le _ _
  have hb := leading_le M N hr hz
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,hu.mul] at he
  rcases he with he|⟨he,h⟩
  · have := hc (r.front (z.mul v.clear g))
    omega
  · have := hf _ _ h
    omega

theorem ends_sound (hr : Fits M N r) (hu : Agrees z u) (hw : Realized N w)
    (hc : Ceiling M cap) (hf : Bound M f) (h : checkEnds z u r w f cap budget g = true) :
    N.len g ≤ budget := by
  simp only [checkEnds,Bool.or_eq_true] at h
  rcases h with (h|h|h)|h <;>
    simpa only [N.len_inv,N.len_mirror] using strip_sound M N hr hu hw hc hf h

theorem hunt_sound (hr : Fits M N r) (hu : Agrees z u) (hw : Realized N w)
    (hc : Ceiling M cap) (hf : Bound M f) {d : ℕ}
    (h : hunt z u r w f cap budget g d = true) : N.len g ≤ budget := by
  induction d generalizing g budget with
  | zero => rw [hunt] at h; exact ends_sound M N hr hu hw hc hf h
  | succ d ih =>
    rw [hunt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    rcases h with h|⟨hb,h|h⟩
    · exact ends_sound M N hr hu hw hc hf h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have he : N.len g ≤ N.len (z.move g i) + 1 := N.enc.move_back _ _
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have he : N.len (z.mirror g) ≤ N.len (z.move (z.mirror g) i) + 1 := N.enc.move_back _ _
      rw [N.len_mirror] at he
      omega

theorem finish_sound [BEq F] [LawfulBEq F] (hr : Fits M N r) (hu : Agrees z u)
    (hw : Realized N w) (hc : Ceiling M cap) (hf : Bound M f) (ha : Bound M a)
    (ht : 0 < target) : Recognizes N target keys (finish z u r w f a cap target keys) := by
  intro b hb h
  have hl : target ≤ N.len b := hb.1
  have fail (hc : N.len b ≤ target-1) : N.Named keys b := by omega
  simp only [finish,Bool.or_eq_true] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · exact fail (ends_sound M N hr hu hw hc hf h)
  · exact fail (hunt_sound M N hr hu hw hc hf h)
  · exact N.exceptional_named h
  all_goals exact fail (hunt_sound M N hr hu hw hc ha h)

theorem cascade_sound {tests : List (ℕ × (E → Bool))} {b : E} {p : E → Bool}
    (hf : Bound M f) (hm : (t,p) ∈ tests) (hl : t ≤ M.len b)
    (h : cascade o f tests b = true) : restore o p b = true := by
  have hx := List.all_eq_true.mp h (t,p) hm
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  rcases hx with ⟨ht,hx⟩|hx
  · have := hf _ _ hx
    omega
  exact hx

theorem close_bound {c : Chart} {a : ByteArray} {v : Arithmetic E} {ws : Paths k q E}
    (ha : valid o c a cap = true) (hu : Agrees o v) (hw : Realized M ws) (d : ℕ) :
    Bound M (fun j b => close o ws (value v c a) j b d) :=
  fun _ _ h => close_sound M ha hu hw h

end UnitriangularModularDiameter.Exact.Frames.Relay
