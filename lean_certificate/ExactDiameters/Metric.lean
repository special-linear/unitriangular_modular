module

public import FixedModulusDiameter.Binary

/-!
# Signed word length and exact diameter

The parameter `d` counts adjacent pairs in a matrix of size `d + 1`.
Distances start at the identity. Both signs of each adjacent transvection
cost one, including when the two signs give the same matrix.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

open FixedModulus.Binary

set_option autoImplicit false

variable {d m k : ℕ} {g h : Unitriangular d m}

/-- Minimum number of signed letters representing a matrix. -/
noncomputable def wordLength (g : Unitriangular d m) : ℕ :=
  (cayleyGraph d m).dist 1 g

theorem coe_wordLength (g : Unitriangular d m) :
    (wordLength g : ℕ∞) = (cayleyGraph d m).edist 1 g :=
  (cayleyGraph_connected 1 g).coe_dist_eq_edist

theorem wordLength_le_iff (g : Unitriangular d m) (k : ℕ) :
    wordLength g ≤ k ↔ ∃ w : Word d, w.eval m = g ∧ w.length ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), coe_wordLength, edist_le_iff_exists_word]

theorem length_le_of_eval {w : Word d} (hw : w.eval m = g) : wordLength g ≤ w.length :=
  (wordLength_le_iff _ _).mpr ⟨w, hw, le_rfl⟩

theorem shortest_word (g : Unitriangular d m) :
    ∃ w : Word d, w.eval m = g ∧ w.length = wordLength g := by
  obtain ⟨w, he, hl⟩ := (wordLength_le_iff g _).mp le_rfl
  exact ⟨w, he, le_antisymm hl (length_le_of_eval he)⟩

theorem cost_iff : Cost g k ↔ wordLength g ≤ k := by
  rw [← Nat.cast_le (α := ℕ∞), coe_wordLength]
  constructor
  · intro hc
    simpa only [one_mul] using hc 1
  · intro hc u
    let e : cayleyGraph d m ≃g cayleyGraph d m :=
      { toEquiv := Equiv.mulLeft u
        map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right }
    have he := e.edist_eq 1 g
    change (cayleyGraph d m).edist (u * 1) (u * g) = _ at he
    rw [mul_one] at he
    exact he.trans_le hc

theorem length_mul (g h : Unitriangular d m) :
    wordLength (g * h) ≤ wordLength g + wordLength h :=
  cost_iff.mp ((cost_iff.mpr le_rfl).mul (cost_iff.mpr le_rfl))

theorem length_inv (g : Unitriangular d m) : wordLength g⁻¹ = wordLength g := by
  refine le_antisymm (cost_iff.mp (cost_iff.mpr le_rfl).inv) ?_
  simpa only [inv_inv] using
    (cost_iff.mp (cost_iff.mpr (le_refl (wordLength g⁻¹))).inv)

theorem wordLength_le_diameter (g : Unitriangular d m) :
    (wordLength g : ℕ∞) ≤ diameter d m := by
  rw [coe_wordLength]
  exact SimpleGraph.edist_le_ediam

theorem diameter_le_iff :
    diameter d m ≤ (k : ℕ∞) ↔ ∀ g : Unitriangular d m, wordLength g ≤ k := by
  constructor
  · intro h g
    exact (Nat.cast_le (α := ℕ∞)).mp ((wordLength_le_diameter g).trans h)
  · intro h
    apply SimpleGraph.ediam_le_iff.mpr
    intro u v
    simpa using cost_iff.mpr (h (u⁻¹ * v)) u

/-- A prefix of a shortest word realizes every smaller distance. -/
theorem exists_level (hg : k ≤ wordLength g) :
    ∃ h : Unitriangular d m, wordLength h = k := by
  obtain ⟨w, hw, hl⟩ := shortest_word g
  let a := Word.eval (w.take k) m
  let b := Word.eval (w.drop k) m
  have he : a * b = g := by
    unfold a b
    rw [← Word.eval_append, List.take_append_drop, hw]
  have ha : wordLength a ≤ (w.take k).length := length_le_of_eval rfl
  have hb : wordLength b ≤ (w.drop k).length := length_le_of_eval rfl
  rw [List.length_take] at ha
  rw [List.length_drop] at hb
  have hab := length_mul a b
  rw [he] at hab
  exact ⟨a, by omega⟩

/-- Ruling out just the first forbidden distance gives a global bound. -/
theorem diameter_le_of_missing_level
    (missing : ∀ g : Unitriangular d m, wordLength g ≠ k + 1) :
    diameter d m ≤ (k : ℕ∞) := by
  apply diameter_le_iff.mpr
  intro g
  by_contra! h
  obtain ⟨x, hx⟩ := exists_level (Nat.succ_le_of_lt h)
  exact missing x hx

/-- Exclude every word up to and including the specified budget. -/
def Excludes (g : Unitriangular d m) (budget : ℕ) : Prop :=
  ∀ w : Word d, w.eval m = g → budget < w.length

theorem excludes_iff : Excludes g k ↔ k < wordLength g := by
  obtain ⟨w, hw, hl⟩ := shortest_word g
  exact ⟨fun h => hl ▸ h w hw, fun h _ he => h.trans_le (length_le_of_eval he)⟩

/-- Strip a possible first letter. Every branch needs an exclusion. -/
theorem excludes_succ (g : Unitriangular d m) (k : ℕ) :
    Excludes g (k + 1) ↔ g ≠ 1 ∧
      ∀ (i : Fin d) (s : ℤˣ), Excludes ((X i (s : ℤ))⁻¹ * g) k := by
  constructor
  · intro h
    constructor
    · rintro rfl
      exact Nat.not_lt_zero _ (h [] rfl)
    · intro i s w hw
      have he : Word.eval ((i,s) :: w) m = g := by
        change X i (s : ℤ) * w.eval m = g
        rw [hw, mul_inv_cancel_left]
      exact Nat.lt_of_succ_lt_succ (h _ he)
  · rintro ⟨hne, branches⟩ (_ | ⟨⟨i,s⟩, w⟩) he
    · exact (hne he.symm).elim
    · change X i (s : ℤ) * Word.eval w m = g at he
      exact Nat.succ_lt_succ (branches i s w (by rw [← he, inv_mul_cancel_left]))

theorem Excludes.diameter_lower (h : Excludes g k) :
    ((k + 1 : ℕ) : ℕ∞) ≤ diameter d m :=
  ((Nat.cast_le (α := ℕ∞)).mpr (Nat.succ_le_of_lt (excludes_iff.mp h))).trans
    (wordLength_le_diameter g)

/-- For even moduli the first superdiagonal records length modulo two. -/
def parity (hm : 2 ∣ m) (g : Unitriangular d m) : ZMod 2 :=
  ZMod.castHom hm (ZMod 2) (∑ i, firstSuperdiagonal g i)

theorem parity_eval (hm : 2 ∣ m) (w : Word d) :
    parity hm (w.eval m) = (w.length : ZMod 2) := by
  unfold parity
  simp only [firstSuperdiagonal_word, map_sum, map_intCast]
  induction w with
  | nil => simp [Word.netInventory, Word.project]
  | cons a w ih =>
    simp only [Word.netInventory_cons, Int.cast_add, Finset.sum_add_distrib, ih,
      List.length_cons, Nat.cast_add, Nat.cast_one, apply_ite, Int.cast_zero]
    have hs : ((a.2 : ℤ) : ZMod 2) = 1 := by
      rcases Int.units_eq_one_or a.2 with he | he <;> rw [he] <;> decide
    simp [hs, add_comm]

theorem parity_length (hm : 2 ∣ m) (g : Unitriangular d m) :
    parity hm g = (wordLength g : ZMod 2) := by
  obtain ⟨w, rfl, hl⟩ := shortest_word g
  rw [parity_eval, hl]

/-- At the matching parity, excluding through k also excludes k + 1. -/
theorem Excludes.diameter_lower_of_parity (h : Excludes g k) (hm : 2 ∣ m)
    (hp : parity hm g = (k : ZMod 2)) : ((k + 2 : ℕ) : ℕ∞) ≤ diameter d m := by
  rw [parity_length, ZMod.natCast_eq_natCast_iff'] at hp
  have hk := excludes_iff.mp h
  exact ((Nat.cast_le (α := ℕ∞)).mpr (show k + 2 ≤ wordLength g by omega)).trans
    (wordLength_le_diameter g)

end UnitriangularModularDiameter.Exact
