module

public import ExactDiameters.Symmetry
public import ExactDiameters.Coordinates

/-! # Upper bounds by testing one distance and its neighbors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

open FixedModulus.Binary

set_option autoImplicit false

variable {d m k t : ℕ} {g h : Unitriangular d m}

/-- At even modulus, a test at level k can be restricted to its own parity. -/
def High (k : ℕ) (g : Unitriangular d m) : Prop :=
  k ≤ wordLength g ∧ (2 ∣ m → (wordLength g : ZMod 2) = (k : ZMod 2))

theorem high_of_eq (he : wordLength g = k) : High k g :=
  ⟨he.ge, fun _ => congrArg Nat.cast he⟩

theorem High.orient (hg : High k g) (ho : Orientation g h) : High k h := by
  unfold High at *
  rwa [ho.length_eq]

/-- Any representing word has the parity of the shortest word at even modulus. -/
theorem parity_of_eval (hm : 2 ∣ m) {w : Word d} (he : w.eval m = g) :
    (wordLength g : ZMod 2) = (w.length : ZMod 2) := by
  rw [← parity_length hm, ← he, parity_eval]

/-- Removing t prescribed letters leaves at least k-t steps. At even
modulus the remaining length also has the prescribed parity. -/
theorem High.residual {e : ℕ} {b : Unitriangular e m} {v : Word d}
    (hg : High k g) (hv : v.eval m = g)
    (hlen : v.length = t + wordLength b) (ht : t ≤ k) : High (k-t) b := by
  obtain ⟨hk, hp⟩ := hg
  have hb := length_le_of_eval hv
  constructor
  · omega
  · intro hm
    have he := (parity_of_eval hm hv).symm.trans (hp hm)
    rw [hlen, Nat.cast_add] at he
    rw [Nat.cast_sub ht, ← he, add_sub_cancel_left]

/-- A representative list may contain additional short elements. -/
def Covers (d m k : ℕ) (keys : List ℕ) : Prop :=
  ∀ g : Unitriangular d m, High k g →
    ∃ a ∈ keys, Represents g (ofKey d m a)

/-- Positive products are a separate obligation from coverage. -/
def ShortProducts (d m k : ℕ) (keys : List ℕ) : Prop :=
  ∀ a ∈ keys, ∃ w : Word d, w.eval m = ofKey d m a ∧ w.length ≤ k

theorem diameter_le_of_cover {keys : List ℕ} (cover : Covers d m (k+1) keys)
    (short : ShortProducts d m k keys) : diameter d m ≤ (k : ℕ∞) := by
  apply diameter_le_of_missing_level
  intro g he
  obtain ⟨a, ha, hr⟩ := cover g (high_of_eq he)
  have hl := (wordLength_le_iff _ _).mpr (short a ha)
  rw [hr.length_eq, he] at hl
  exact Nat.not_succ_le_self k hl

theorem diameter_le_of_empty_cover (cover : Covers d m (k+1) []) :
    diameter d m ≤ (k : ℕ∞) :=
  diameter_le_of_cover cover (by simp [ShortProducts])

/-- Test a neighbor from either end of a word. -/
def Neighbor (g h : Unitriangular d m) : Prop :=
  ∃ (i : Fin d) (s : ℤˣ), h = g * X i (s : ℤ) ∨ h = X i (s : ℤ) * g

theorem High.neighbor (hg : High (k+1) g) (hn : Neighbor g h) : High k h := by
  obtain ⟨w, hw, hl⟩ := shortest_word h
  obtain ⟨i, s, he | he⟩ := hn
  · have he' : Word.eval (w ++ [(i,-s)]) m = g := by
      rw [Word.eval_append, hw, he]
      simp [Word.eval, X]
    exact hg.residual (b := h) (t := 1) he' (by simp [hl, add_comm]) (by omega)
  · have he' : Word.eval ((i,-s) :: w) m = g := by
      change generator m i ^ ((↑(-s)) : ℤ) * w.eval m = g
      rw [hw, he]
      simp [X]
    exact hg.residual (b := h) (t := 1) he' (by simp [hl, add_comm]) (by omega)

/-- Require the necessary test at the current matrix, then at every neighbor
with a budget one lower. At level zero there is no further restriction. -/
def Neighborhood (test : ℕ → Unitriangular d m → Prop) :
    ℕ → ℕ → Unitriangular d m → Prop
  | 0, k, g => test k g
  | _+1, 0, g => test 0 g
  | depth+1, k+1, g => test (k+1) g ∧
      ∀ h, Neighbor g h → Neighborhood test depth k h

theorem neighborhood_sound {test : ℕ → Unitriangular d m → Prop}
    (necessary : ∀ j x, High j x → test j x) (depth : ℕ) (hg : High k g) :
    Neighborhood test depth k g := by
  induction depth generalizing k g with
  | zero => exact necessary _ _ hg
  | succ depth ih =>
    cases k with
    | zero => exact necessary _ _ hg
    | succ k => exact ⟨necessary _ _ hg, fun _ hn => ih (hg.neighbor hn)⟩

/-- If every long matrix of the tested parity vanishes at one adjacent entry,
the positive and negative neighbors of a matrix at level k+1 cannot both pass. -/
theorem diameter_le_of_zero_entry (hm : 2 < m) (i : Fin d)
    (zero : ∀ g : Unitriangular d m, High k g → firstSuperdiagonal g i = 0) :
    diameter d m ≤ (k : ℕ∞) := by
  apply diameter_le_of_missing_level
  intro g he
  have step (s : ℤˣ) : firstSuperdiagonal g i + ((s : ℤ) : ZMod m) = 0 := by
    have hz := zero _ ((high_of_eq he).neighbor
      (h := g * X i (s : ℤ)) ⟨i, s, Or.inl rfl⟩)
    rw [firstSuperdiagonal_mul] at hz
    unfold firstSuperdiagonal at *
    rw [show X (m := m) i (s : ℤ) = 1 * X i (s : ℤ) from (one_mul _).symm, col] at hz
    have hne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
    change matrix g i.castSucc i.succ + ((1 : SquareMatrix d m) i.castSucc i.succ +
      _ * (1 : SquareMatrix d m) i.castSucc i.castSucc) = 0 at hz
    simpa [Matrix.one_apply_ne hne] using hz
  have h1 := step 1
  have h2 := step (-1)
  have h := add_left_cancel (h1.trans h2.symm)
  simp only [Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] at h
  have hz : ((2 : ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]
    exact h
  exact hm.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))

end UnitriangularModularDiameter.Exact
