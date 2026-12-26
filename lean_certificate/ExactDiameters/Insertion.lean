module

public import ExactDiameters.InsertionFormula
public import ExactDiameters.Normalization

/-! # Middle-word coverage in size five -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m : ℕ}

/-- Lowercase letters are positive, uppercase letters negative. -/
def middleLetter : Char → Option (Fin 2 × ℤˣ)
  | 'b' => some (0, 1)
  | 'B' => some (0, -1)
  | 'c' => some (1, 1)
  | 'C' => some (1, -1)
  | _ => none

/-- Each line starts with the three middle entries. Membership alone never
certifies those entries, which are required explicitly by `Fits.middle`. -/
def middleWords (s : String) : List (Word 2) :=
  (s.splitOn "\n").flatMap fun line =>
    ((line.trimAscii.toString.splitOn " ").drop 3).filterMap fun word =>
      word.toList.mapM middleLetter

/-- The selected middle words must cover every normalized matrix, including
every possible corner, within the first-superdiagonal lower bound. -/
def Covers (m : ℕ) (words : List (Word 2)) : Prop :=
  ∀ g : Unitriangular 4 m, Normalized g →
    ∃ w ∈ words, ∃ a b : Gap w → ZMod m, Fits g w a b ∧ cost w a b ≤ 4 * q m

theorem exact_of_cover (hm : 2 ≤ m) {words : List (Word 2)} (cover : Covers m words) :
    diameter 4 m = (4 * q m : ℕ) := by
  refine le_antisymm (diameter_le_iff.mpr ?_) (remark1_diameter_lower_bound (by omega))
  intro g
  obtain ⟨y, hr, hy⟩ := normalize hm g
  obtain ⟨w, _, a, b, hab, hcost⟩ := cover y hy
  obtain ⟨v, hv, hl⟩ := realize hab
  rw [← hr.length_eq]
  exact (wordLength_le_iff _ _).mpr ⟨v, hv, hl.trans_le hcost⟩

def words17 := middleWords (include_str "certificates/Middle17.txt")
def words18 := middleWords (include_str "certificates/Middle18.txt")
def words19 := middleWords (include_str "certificates/Middle19.txt")
def words20 := middleWords (include_str "certificates/Middle20.txt")

#guard [words17.length, words18.length, words19.length, words20.length] == [9105,4342,5444,5388]

theorem cover_mod_17 : Covers 17 words17 := by sorry
theorem cover_mod_18 : Covers 18 words18 := by sorry
theorem cover_mod_19 : Covers 19 words19 := by sorry
theorem cover_mod_20 : Covers 20 words20 := by sorry

end UnitriangularModularDiameter.Exact.Insertion
