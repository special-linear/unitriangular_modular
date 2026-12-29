module

public import ExactDiameters.Coordinates
public import ExactDiameters.Exclusions.BinaryLower
public import ExactDiameters.Exclusions.PrimeProof
public import ExactDiameters.PrimeCases
public import ExactDiameters.PrimeSeven
public import ExactDiameters.SevenSquared
public import ExactDiameters.Exclusions.CornerProof
public import ExactDiameters.CornerCases
public import ExactDiameters.Exclusions.ParityProof
public import ExactDiameters.ParityCheck
public import ExactDiameters.Exclusions.MixedProof
public import ExactDiameters.MixedCheck
public import ExactDiameters.Exclusions.BlockProof
public import ExactDiameters.BlockCheck
public import ExactDiameters.Exclusions.FourProof
public import ExactDiameters.FourCheck
public import ExactDiameters.Exclusions.PairProof
public import ExactDiameters.PairCheck8
public import ExactDiameters.PairCheck9
public import FixedModulusDiameter.Target
public import FixedModulusDiameter.Bounds
import Mathlib.Tactic.FinCases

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

/-! ## Shorter-word exclusions -/

open PrimeFlag in
set_option maxHeartbeats 3000000 in
theorem exclude_6_mod_7 : Excludes (centralTriple 7 3 3) 24 := by
  let : Fact (Nat.Prime (6+1)) := ⟨by decide⟩
  apply PrimeFlag.excludes (m := 6) (by decide) inv7 _ rows6 pivots6
    coeff6 _ _ _ _ _ check6
  · unfold Valid
    decide +kernel
  · constructor
    · decide +kernel
    · apply BinaryFlag.lower_of_check
      decide +kernel
    · unfold Function.Injective
      decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold Tracks
    decide +kernel
  · exact ⟨by simp, by simp⟩
  · decide +kernel

open PairColumns in
set_option maxHeartbeats 3000000 in
theorem exclude_6_mod_8 : Excludes witness_6_mod_8 26 := by
  have hi : witness_6_mod_8⁻¹ =
      ofUpper (m := 8) (fun i j => inverse8[i.val][j.val]) := by
    apply inv_eq_of_mul_eq_one_left
    apply matrix_injective
    decide +kernel
  apply PairColumns.excludes mod8_sound _ _ check8
  · decide +kernel
  · rw [hi]
    decide +kernel

open PairColumns in
set_option maxHeartbeats 3000000 in
theorem exclude_6_mod_9 : Excludes (centralTriple 9 4 3) 26 := by
  have hi : (centralTriple 9 4 3)⁻¹ =
      ofUpper (m := 9) (fun i j => inverse9[i.val][j.val]) := by
    apply inv_eq_of_mul_eq_one_left
    apply matrix_injective
    decide +kernel
  apply PairColumns.excludes mod9_sound _ _ check9
  · decide +kernel
  · rw [hi]
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem exclude_6_mod_10 : Excludes (centralTriple 10 5 4) 30 := by
  have hi : (centralTriple 10 5 4)⁻¹ = centralTriple 10 5 6 := by
    apply inv_eq_of_mul_eq_one_left
    apply matrix_injective
    decide +kernel
  apply ParityColumns.excludes _ _ _ ParityColumns.checked
  · rfl
  · rw [hi]
    rfl
  · apply ParityColumns.target_fixed
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem exclude_6_mod_11 : Excludes (adjacentAndCorner 11 3) 29 := by
  exact Corner.excludes (m := 10) (r := 5) (extra := 4)
    (q := 5) (z := 3) (by unfold Corner.Target; repeat' first | rfl | apply And.intro)
    (by decide +kernel) Corner.check11

theorem exclude_6_mod_12 : Excludes (adjacentAndCorner 12 1) 32 := by
  exact Corner.excludes (m := 11) (r := 6) (extra := 2)
    (q := 6) (z := 1) (by unfold Corner.Target; repeat' first | rfl | apply And.intro)
    (by decide +kernel) Corner.check12

set_option maxHeartbeats 3000000 in
theorem exclude_7_mod_4 : Excludes (antidiagonal 6 4) 28 := by
  have he : (antidiagonal 6 4)⁻¹ = antidiagonal 6 4 := by
    apply inv_eq_of_mul_eq_one_left
    apply matrix_injective
    decide +kernel
  apply FourColumns.excludes _ _ FourColumns.checked
  · decide +kernel
  · rw [he]
    decide +kernel

open PrimeFlag in
set_option maxHeartbeats 3000000 in
theorem exclude_7_mod_5 : Excludes (antidiagonal 6 5) 29 := by
  let : Fact (Nat.Prime (4+1)) := ⟨by decide⟩
  apply PrimeFlag.excludes (m := 4) (by decide) inv5 _ rows7 pivots7
    coeff7 _ _ _ _ _ check7
  · unfold Valid
    decide +kernel
  · constructor
    · decide +kernel
    · apply BinaryFlag.lower_of_check
      decide +kernel
    · unfold Function.Injective
      decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold Tracks
    decide +kernel
  · apply fresh_initial _ _ 2
    · decide +kernel
    · funext i
      exact (by decide +kernel : ∀ i, BinaryFlag.pivot pivots7 i = FixedModulus.Pivots.target i) i
  · decide +kernel

set_option maxHeartbeats 3000000 in
theorem exclude_7_mod_6 : Excludes (antidiagonal 6 6) 32 := by
  apply MixedColumns.excludes _ _ _ MixedColumns.checked
  · rfl
  · apply inv_eq_of_mul_eq_one_left
    apply matrix_injective
    decide +kernel
  · apply MixedColumns.target_fixed
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

open PrimeFlag in
set_option maxHeartbeats 3000000 in
theorem exclude_7_mod_7 : Excludes (antidiagonal 6 7) 33 := by
  let : Fact (Nat.Prime (6+1)) := ⟨by decide⟩
  apply PrimeFlag.excludes (m := 6) (by decide) inv7 _ rows7mod7 pivots7mod7
    coeff7mod7 _ _ _ _ _ check7mod7
  · unfold Valid
    decide +kernel
  · constructor
    · decide +kernel
    · apply BinaryFlag.lower_of_check
      decide +kernel
    · unfold Function.Injective
      decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold Tracks
    decide +kernel
  · apply fresh_initial _ _ 3
    · decide +kernel
    · funext i
      exact (by decide +kernel : ∀ i, BinaryFlag.pivot pivots7mod7 i = FixedModulus.Pivots.target i) i
  · decide +kernel

set_option maxHeartbeats 3000000 in
theorem exclude_8_mod_4 : Excludes (antidiagonal 7 4) 36 := by
  apply BlockColumns.excludes _ _ _ BlockColumns.checked
  · rfl
  · apply inv_eq_of_mul_eq_one_left
    apply matrix_injective
    decide +kernel
  · apply BlockColumns.target_fixed
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

open PrimeFlag in
set_option maxHeartbeats 3000000 in
theorem exclude_8_mod_5 : Excludes (antidiagonal 7 5) 37 := by
  let : Fact (Nat.Prime (4+1)) := ⟨by decide⟩
  apply PrimeFlag.excludes (m := 4) (by decide) inv5 _ rows8 pivots8
    coeff8 _ _ _ _ _ check8
  · unfold Valid
    decide +kernel
  · constructor
    · decide +kernel
    · apply BinaryFlag.lower_of_check
      decide +kernel
    · unfold Function.Injective
      decide +kernel
    · decide +kernel
    · decide +kernel
  · unfold Tracks
    decide +kernel
  · apply fresh_initial _ _ 2
    · decide +kernel
    · funext i
      exact (by decide +kernel : ∀ i, BinaryFlag.pivot pivots8 i = FixedModulus.Pivots.target i) i
  · decide +kernel

/-! ## Diameter lower bounds -/

/-- In size five the target is already reached by the abelian quotient. -/
theorem lower_5_mod_17 : 32 ≤ diameter 4 17 :=
  remark1_diameter_lower_bound (d := 4) (m := 17) (by decide)

theorem lower_5_mod_18 : 36 ≤ diameter 4 18 :=
  remark1_diameter_lower_bound (d := 4) (m := 18) (by decide)

theorem lower_5_mod_19 : 36 ≤ diameter 4 19 :=
  remark1_diameter_lower_bound (d := 4) (m := 19) (by decide)

theorem lower_5_mod_20 : 40 ≤ diameter 4 20 :=
  remark1_diameter_lower_bound (d := 4) (m := 20) (by decide)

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

theorem lower_9_mod_3 : 40 ≤ diameter 8 3 :=
  (FixedModulus.proposition1 (n := 9) (m := 3) (by decide) (by decide)).1

end

end UnitriangularModularDiameter.Exact
