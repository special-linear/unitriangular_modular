module

public import ExactDiameters.MiddleChecks
public import ExactDiameters.InsertionPlans
public import ExactDiameters.RunChecks
public import ExactDiameters.Insertion.GapFinish

/-! # Middle-word coverage in size five -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Insertion

set_option autoImplicit false

variable {m : ℕ}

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

/-- The selected words have already supplied every middle block within
half the budget. It remains to cover the outer triples up to sign and the
corner, except for the cases obtained by using only the two extreme gaps. -/
theorem covers_of_remaining [NeZero m] {words : List (Word 2)}
    (h : ShortMiddle m words) (rest : Remaining m words) : Covers m words := by
  intro g hg
  let x := (matrix g 1 2, matrix g 2 3, matrix g 1 3)
  let u : Side m := fun j => matrix g 0 j.succ.castSucc
  let v : Side m := fun i => matrix g i.succ.castSucc 4
  obtain ⟨w, hw, he, a, b, hr, hc, hz, hl⟩ :=
    attain_all h rest (x := x) hg u v (matrix g 0 4)
  exact ⟨w,hw,a,b,⟨middle_of_entries he, fun j => (congrFun hr j).symm,
    fun i => (congrFun hc i).symm, hz.symm⟩,hl⟩

/-- Checking the middle blocks and filling the corner masks are
independent. They may use different words from the same list. -/
theorem covers_of_masks [NeZero m] {words : List (Word 2)}
    (middle : ShortMiddle m words) (masks : FullMasks m words) : Covers m words :=
  covers_of_remaining middle (remaining_of_masks masks)

theorem covers_of_plans [NeZero m] {words : List (Word 2)}
    (middle : ShortMiddle m words) (pairings : RunPairings m words)
    (plans : PlanCoverage m words) : Covers m words :=
  covers_of_masks middle (masks_of_plans pairings plans)

end UnitriangularModularDiameter.Exact.Insertion
