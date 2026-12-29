module

public import ExactDiameters.Coordinates
public import ExactDiameters.Exclusions.BinaryProof
public import ExactDiameters.BinaryCases
meta import ExactDiameters.Exclusions.BinaryProof
meta import ExactDiameters.BinaryCases

/-! # Binary witnesses and lower bounds in sizes nine through eleven

The nonzero positions in the strict upper triangles use one-based indices.
In each case the inversion search excludes all words up to two below the
claimed lower bound. The adjacent entries determine the remaining parity. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact

set_option autoImplicit false

noncomputable section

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

open BinaryFlag in
set_option maxHeartbeats 3000000 in
theorem exclude_9_mod_2 : Excludes witness_9_mod_2 41 := by
  apply BinaryFlag.excludes (by decide) rows9 pivots9 _ _ check9
  · have hm : matrix witness_9_mod_2 = decode (#v[265, 130, 68, 8, 272, 96, 64, 128, 256] : Rows 9) := by
      decide +kernel
    rw [hm]
    constructor
    · native_decide
    · apply lower_of_check
      native_decide
    · unfold Function.Injective
      native_decide
    · native_decide
    · native_decide
  · decide +kernel

open BinaryFlag in
set_option maxHeartbeats 3000000 in
theorem exclude_10_mod_2 : Excludes witness_10_mod_2 51 := by
  apply BinaryFlag.excludes (by decide) rows10 pivots10 _ _ check10
  · have hm : matrix witness_10_mod_2 = decode (#v[529, 802, 132, 56, 16, 32, 576, 128, 256, 512] : Rows 10) := by
      decide +kernel
    rw [hm]
    constructor
    · native_decide
    · apply lower_of_check
      native_decide
    · unfold Function.Injective
      native_decide
    · native_decide
    · native_decide
  · decide +kernel

open BinaryFlag in
set_option maxHeartbeats 3000000 in
theorem exclude_11_mod_2 : Excludes witness_11_mod_2 62 := by
  apply BinaryFlag.excludes (by decide) rows11 pivots11 _ _ check11
  · have hm : matrix witness_11_mod_2 = decode (#v[1073, 530, 260, 136, 16, 32, 576, 128, 256, 512, 1024] : Rows 11) := by
      decide +kernel
    rw [hm]
    constructor
    · native_decide
    · apply lower_of_check
      native_decide
    · unfold Function.Injective
      native_decide
    · native_decide
    · native_decide
  · decide +kernel

theorem lower_9_mod_2 : 43 ≤ diameter 8 2 :=
  exclude_9_mod_2.diameter_lower_of_parity (by decide) (by decide)

theorem lower_10_mod_2 : 53 ≤ diameter 9 2 :=
  exclude_10_mod_2.diameter_lower_of_parity (by decide) (by decide)

theorem lower_11_mod_2 : 64 ≤ diameter 10 2 :=
  exclude_11_mod_2.diameter_lower_of_parity (by decide) (by decide)

end

end UnitriangularModularDiameter.Exact
