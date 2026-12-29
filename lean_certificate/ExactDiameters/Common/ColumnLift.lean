module

public import ExactDiameters.Common.Columns

/-! # Certifying upper bounds by lifting from a subgroup

A packed matrix with column label zero belongs to the subgroup. Its
distance estimate only has to descend to the identity along legal moves.
For each column there is one lift for generation and two clearing paths
for testing. They may have different lengths. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ColumnLift

open FixedModulus.Binary

set_option autoImplicit false

abbrev Step (d : ℕ) := Fin d × Bool

structure Encoding (d m : ℕ) (E : Type) where
  pack : Unitriangular d m → E
  decode : E → Unitriangular d m
  encode : ∀ b, pack (decode b) = b
  restore : ∀ g, decode (pack g) = g
  col : E → ℕ
  col_one : col (pack 1) = 0
  col_eq : ∀ {g h}, col (pack g) = col (pack h) ↔ lastColumn g = lastColumn h
  mul : E → E → E
  product : ∀ b c, decode (mul b c) = decode b * decode c
  mirror : E → E
  reflection : ∀ b, matrix (decode (mirror b)) = reflect (matrix (decode b))
  inv : E → E
  inverse : ∀ b, decode (inv b) = (decode b)⁻¹
  move : E → Step d → E
  unit : Bool → ℤˣ
  action : ∀ b i n, decode (move b (i,n)) = X i (unit n : ℤ) * decode b

variable {d m : ℕ} {E : Type}

namespace Encoding

variable (e : Encoding d m E)

noncomputable def len (b : E) := wordLength (e.decode b)

theorem len_mirror (b : E) : e.len (e.mirror b) = e.len b := length_reflect (e.reflection b)

theorem len_inv (b : E) : e.len (e.inv b) = e.len b := by
  rw [len, e.inverse, length_inv]; rfl

theorem len_mul (b c : E) : e.len (e.mul b c) ≤ e.len b + e.len c := by
  rw [len, e.product]
  exact length_mul _ _

theorem undo_le (b c : E) : e.len c ≤ e.len b + e.len (e.mul b c) := by
  have ht := length_mul (e.decode b)⁻¹ (e.decode (e.mul b c))
  rw [e.product, inv_mul_cancel_left, length_inv] at ht
  rw [len, len, len, e.product]
  exact ht

private theorem letter (i : Fin d) (n : Bool) :
    wordLength (X (m := m) i (e.unit n : ℤ)) ≤ 1 := by
  apply (wordLength_le_iff _ _).mpr
  exact ⟨[(i,e.unit n)], by simp [Word.eval,X], le_rfl⟩

theorem move_back (b : E) (t : Step d) : e.len b ≤ e.len (e.move b t) + 1 := by
  obtain ⟨i,n⟩ := t
  have ht := length_mul (X (m := m) i (e.unit n : ℤ))⁻¹ (e.decode (e.move b (i,n)))
  rw [e.action, inv_mul_cancel_left, length_inv] at ht
  rw [len, len, e.action, add_comm]
  exact ht.trans (Nat.add_le_add_right (e.letter i n) _)

theorem len_one : e.len (e.pack 1) = 0 := by
  rw [len, e.restore]
  exact Nat.eq_zero_of_le_zero ((wordLength_le_iff _ 0).mpr ⟨[],rfl,le_rfl⟩)

theorem path_le (w : List (Step d)) : e.len (w.foldl e.move (e.pack 1)) ≤ w.length := by
  have aux (b : E) (v : List (Step d)) : e.len (v.foldl e.move b) ≤ v.length + e.len b := by
    induction v generalizing b with
    | nil => simp
    | cons t v ih =>
      obtain ⟨i,n⟩ := t
      have hu : e.len (e.move b (i,n)) ≤ 1 + e.len b := by
        rw [len, e.action]
        exact (length_mul _ _).trans (Nat.add_le_add_right (e.letter i n) _)
      rw [List.foldl_cons, List.length_cons]
      specialize ih (e.move b (i,n))
      omega
  simpa only [e.len_one, add_zero] using aux (e.pack 1) w

/-- Equal columns imply that the quotient is in the zero fiber. -/
theorem split_off_column (b y : E) (he : e.col b = e.col y) :
    ∃ r : E, e.col r = 0 ∧ e.mul b r = y := by
  let g := (e.decode b)⁻¹ * e.decode y
  have hc : lastColumn (e.decode b) = lastColumn (e.decode y) := by
    rw [← e.col_eq, e.encode, e.encode, he]
  have hz : e.col (e.pack g) = 0 := by
    rw [← e.col_one, e.col_eq]
    have h := lastColumn_mul (e.decode b)⁻¹ hc
    rw [inv_mul_cancel] at h
    exact h.symm
  refine ⟨e.pack g,hz,?_⟩
  apply Function.LeftInverse.injective (show Function.LeftInverse e.pack e.decode from e.encode)
  rw [e.product, e.restore]
  exact mul_inv_cancel_left _ _

/-- A ball may be supplied by an untrusted program. Only the local
inequalities and the zero case are used in this induction. -/
theorem descent (estimate : E → ℕ)
    (step : ∀ b, e.col b = 0 → b = e.pack 1 ∨
      ∃ c, e.col c = 0 ∧ estimate c < estimate b ∧ e.len b ≤ e.len c + 1)
    (b : E) (hz : e.col b = 0) : e.len b ≤ estimate b := by
  induction h : estimate b using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rcases step b hz with rfl | ⟨c,hc,hl,ht⟩
    · rw [e.len_one]; omega
    have := ih (estimate c) (by omega) c hc rfl
    omega

end Encoding

/-- Link the concrete Boolean tests to the lengths of their clearing
paths. Only the root may use a lower cutoff on column cost. -/
structure Search {d m : ℕ} {E : Type} (e : Encoding d m E) where
  price : E → ℕ
  otherPrice : E → ℕ
  clear : E → E
  other : E → E
  estimate : E → ℕ
  first_le : ∀ b, e.len (clear b) ≤ price b
  other_le : ∀ b, e.len (other b) ≤ otherPrice b
  bound : ∀ b, e.col b = 0 → e.len b ≤ estimate b
  short : E → ℕ → ℕ → Bool
  short_eq : ∀ b k t, short b k t =
    (decide (price b < t) ||
      (let r := e.mul (clear b) b
       e.col r == 0 && decide (estimate r + price b ≤ k)) ||
      (let r := e.mul (other b) b
       e.col r == 0 && decide (estimate r + otherPrice b ≤ k)))
  test : E → ℕ → ℕ → Bool
  test_eq : ∀ b k t, test b k t =
    (short (e.mirror b) k t ||
      (short (e.inv b) k t || short (e.mirror (e.inv b)) k t) || short b k t)
  steps : List (Step d)
  solves : E → ℕ → ℕ → Bool
  init : ∀ b k, solves b k 0 = test b k 0
  next : ∀ b k j, solves b k (j+1) =
    (test b k 0 || (decide (0 < k) &&
      (steps.any (fun i => solves (e.move b i) (k-1) j) ||
        steps.any (fun i => solves (e.move (e.mirror b) i) (k-1) j))))

namespace Search

variable {e : Encoding d m E} (s : Search e) {b : E} {t budget : ℕ}

private theorem short_sound (ht : t ≤ s.price b) (h : s.short b budget t = true) :
    e.len b ≤ budget := by
  have aux (c : E) (l : ℕ) (hl : e.len c ≤ l) (hz : e.col (e.mul c b) = 0)
      (hd : s.estimate (e.mul c b) + l ≤ budget) : e.len b ≤ budget := by
    have := s.bound _ hz
    have := e.undo_le c b
    omega
  simp only [s.short_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (hc|⟨hz,hd⟩)|⟨hz,hd⟩
  · exact (not_lt_of_ge ht hc).elim
  · exact aux _ _ (s.first_le b) hz hd
  · exact aux _ _ (s.other_le b) hz hd

theorem test_sound (ht : ∀ y, e.len y = e.len b → t ≤ s.price y)
    (h : s.test b budget t = true) : e.len b ≤ budget := by
  have aux (y : E) (hy : e.len y = e.len b) (hs : s.short y budget t = true) :
      e.len b ≤ budget := hy ▸ s.short_sound (ht y hy) hs
  simp only [s.test_eq, Bool.or_eq_true] at h
  rcases h with (h|h|h)|h
  · exact aux _ (e.len_mirror b) h
  · exact aux _ (e.len_inv b) h
  · exact aux _ ((e.len_mirror _).trans (e.len_inv b)) h
  · exact aux _ rfl h

theorem solves_sound {depth : ℕ} (h : s.solves b budget depth = true) : e.len b ≤ budget := by
  induction depth generalizing b budget with
  | zero =>
    rw [s.init] at h
    exact s.test_sound (fun _ _ => Nat.zero_le _) h
  | succ depth ih =>
    rw [s.next, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    rcases h with h | ⟨hb,h | h⟩
    · exact s.test_sound (fun _ _ => Nat.zero_le _) h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := e.move_back b i
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := e.move_back (e.mirror b) i
      rw [← e.len_mirror]
      omega

end Search

end UnitriangularModularDiameter.Exact.ColumnLift
