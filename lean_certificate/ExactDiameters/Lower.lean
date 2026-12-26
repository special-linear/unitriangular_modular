module

public import ExactDiameters.Coordinates
public import FixedModulusDiameter.Target
public import FixedModulusDiameter.Bounds

/-!
# Matrices requiring long words

The subscripts on witnesses give the matrix size and modulus. In the descriptions
of sparse entries the first row and column have index one. An exclusion budget
is inclusive. The lower bounds for even moduli also use the first superdiagonal
to rule out the next length.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

noncomputable section

/-- Each color must account for its own adjacent entry. The sum of the least
absolute residues is a lower bound before any higher entries are tested. -/
theorem adjacent_lower {d m : ℕ} [NeZero m] (g : Unitriangular d m) :
    ∑ i, (firstSuperdiagonal g i).valMinAbs.natAbs ≤ wordLength g := by
  obtain ⟨w, hw, hl⟩ := shortest_word g
  rw [← hl, word_length_eq_sum_inventory]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (w.netInventory_natAbs_le i)
  apply ZMod.natAbs_min_of_le_div_two m _ _ _ (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs, ← hw, firstSuperdiagonal_word]

/-- In sizes seven and eight the first three antidiagonal entries are ⌊m/2⌋
and all other strict upper entries vanish. -/
def antidiagonal (d m : ℕ) : Unitriangular d m :=
  ofUpper (FixedModulus.Pivots.sample (q m : ZMod m))

/-- The antidiagonal in size six, allowing a different middle coefficient. -/
def centralTriple (m : ℕ) (a b : ZMod m) : Unitriangular 5 m :=
  ofUpper fun i j => match i.val + 1, j.val + 1 with
    | 1, 6 | 2, 5 => a
    | 3, 4 => b
    | _, _ => 0

/-- All five adjacent entries are ⌊m/2⌋. Only the corner is nonzero
above the first superdiagonal when z is nonzero. -/
def adjacentAndCorner (m : ℕ) (z : ZMod m) : Unitriangular 5 m :=
  ofUpper fun i j => if i.val + 1 = j.val then (q m : ZMod m)
    else if i.val = 0 ∧ j.val = 5 then z else 0

def witness_6_mod_8 : Unitriangular 5 8 :=
  ofUpper fun i j => match i.val + 1, j.val + 1 with
    | 1, 2 | 2, 6 | 4, 5 | 5, 6 => 4
    | 1, 3 | 1, 6 => 3
    | 4, 6 => 1
    | _, _ => 0

def witness_9_mod_2 : Unitriangular 8 2 :=
  ofUpper fun i j => match i.val + 1, j.val + 1 with
    | 1, 4 | 1, 9 | 2, 8 | 3, 7 | 5, 9 | 6, 7 => 1
    | _, _ => 0

def witness_10_mod_2 : Unitriangular 9 2 :=
  ofUpper fun i j => match i.val + 1, j.val + 1 with
    | 1, 5 | 1, 10 | 2, 6 | 2, 9 | 2, 10 | 3, 8 | 4, 5 | 4, 6 | 7, 10 => 1
    | _, _ => 0

def witness_11_mod_2 : Unitriangular 10 2 :=
  ofUpper fun i j => match i.val + 1, j.val + 1 with
    | 1, 5 | 1, 6 | 1, 11 | 2, 5 | 2, 10 | 3, 9 | 4, 8 | 7, 10 => 1
    | _, _ => 0

/-! ## Shorter-word exclusions -/

theorem exclude_6_mod_7 : Excludes (centralTriple 7 3 3) 24 := by sorry

theorem exclude_6_mod_8 : Excludes witness_6_mod_8 26 := by sorry

theorem exclude_6_mod_9 : Excludes (centralTriple 9 4 3) 26 := by sorry

theorem exclude_6_mod_10 : Excludes (centralTriple 10 5 4) 30 := by sorry

theorem exclude_6_mod_11 : Excludes (adjacentAndCorner 11 3) 29 := by sorry

theorem exclude_6_mod_12 : Excludes (adjacentAndCorner 12 1) 32 := by sorry

theorem exclude_7_mod_4 : Excludes (antidiagonal 6 4) 28 := by sorry

theorem exclude_7_mod_5 : Excludes (antidiagonal 6 5) 29 := by sorry

theorem exclude_7_mod_6 : Excludes (antidiagonal 6 6) 32 := by sorry

theorem exclude_7_mod_7 : Excludes (antidiagonal 6 7) 33 := by sorry

theorem exclude_8_mod_4 : Excludes (antidiagonal 7 4) 36 := by sorry

theorem exclude_8_mod_5 : Excludes (antidiagonal 7 5) 37 := by sorry

theorem exclude_9_mod_2 : Excludes witness_9_mod_2 41 := by sorry

theorem exclude_10_mod_2 : Excludes witness_10_mod_2 51 := by sorry

theorem exclude_11_mod_2 : Excludes witness_11_mod_2 62 := by sorry

/-! ## Diameter lower bounds -/

theorem lower_6_mod_7 : 25 ≤ diameter 5 7 := exclude_6_mod_7.diameter_lower

theorem lower_6_mod_8 : 28 ≤ diameter 5 8 :=
  exclude_6_mod_8.diameter_lower_of_parity (by decide) (by decide)

theorem lower_6_mod_9 : 27 ≤ diameter 5 9 := exclude_6_mod_9.diameter_lower

theorem lower_6_mod_10 : 32 ≤ diameter 5 10 :=
  exclude_6_mod_10.diameter_lower_of_parity (by decide) (by decide)

theorem lower_6_mod_11 : 30 ≤ diameter 5 11 := exclude_6_mod_11.diameter_lower

theorem lower_6_mod_12 : 34 ≤ diameter 5 12 :=
  exclude_6_mod_12.diameter_lower_of_parity (by decide) (by decide)

theorem lower_7_mod_4 : 30 ≤ diameter 6 4 :=
  exclude_7_mod_4.diameter_lower_of_parity (by decide) (by decide)

theorem lower_7_mod_5 : 30 ≤ diameter 6 5 := exclude_7_mod_5.diameter_lower

theorem lower_7_mod_6 : 34 ≤ diameter 6 6 :=
  exclude_7_mod_6.diameter_lower_of_parity (by decide) (by decide)

theorem lower_7_mod_7 : 34 ≤ diameter 6 7 := exclude_7_mod_7.diameter_lower

/-- The general bound ⌊n²/2⌋ is attained in both ternary cases. -/
theorem lower_8_mod_3 : 32 ≤ diameter 7 3 :=
  (FixedModulus.proposition1 (n := 8) (m := 3) (by decide) (by decide)).1

theorem lower_8_mod_4 : 38 ≤ diameter 7 4 :=
  exclude_8_mod_4.diameter_lower_of_parity (by decide) (by decide)

theorem lower_8_mod_5 : 38 ≤ diameter 7 5 := exclude_8_mod_5.diameter_lower

theorem lower_9_mod_2 : 43 ≤ diameter 8 2 :=
  exclude_9_mod_2.diameter_lower_of_parity (by decide) (by decide)

theorem lower_9_mod_3 : 40 ≤ diameter 8 3 :=
  (FixedModulus.proposition1 (n := 9) (m := 3) (by decide) (by decide)).1

theorem lower_10_mod_2 : 53 ≤ diameter 9 2 :=
  exclude_10_mod_2.diameter_lower_of_parity (by decide) (by decide)

theorem lower_11_mod_2 : 64 ≤ diameter 10 2 :=
  exclude_11_mod_2.diameter_lower_of_parity (by decide) (by decide)

end

end UnitriangularModularDiameter.Exact
