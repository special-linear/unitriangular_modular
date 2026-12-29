module

public import ExactDiameters.Lifts.ModEightDescent

/-! # Upper bounds by clearing a column, possibly after a few moves -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ModEightBall

set_option autoImplicit false

theorem plan_cost (v : ℕ) :
    len (get v).build ≤ (get v).first.length ∧ len (get v).clear ≤ (get v).first.length ∧
      len (get v).other ≤ (get v).last.length := by
  have hr (w : Path) : len (run (reverse w)) ≤ w.length := by
    simpa only [reverse, List.length_map, List.length_reverse] using run_le (reverse w)
  simp only [get, plans, Vector.getElem_ofFn, plan]
  exact ⟨hr _,run_le _,run_le _⟩

noncomputable def search {a : ByteArray} (ha : every (descends a) size = true) :
    ColumnLift.Search model where
  price := price
  otherPrice := fun b => (get (col b)).last.length
  clear := fun b => (get (col b)).clear
  other := fun b => (get (col b)).other
  estimate := fun b => dist a (base b)
  first_le := fun b => (plan_cost (col b)).2.1
  other_le := fun b => (plan_cost (col b)).2.2
  bound := subgroup_bound ha
  short := short a
  short_eq := by intros; rfl
  test := test a
  test_eq := by intros; rfl
  steps := steps
  solves := solves a
  init := by intros; rw [solves]
  next := by intros; rw [solves]; rfl

variable {a : ByteArray} (ha : every (descends a) size = true) {b : E} {k d : ℕ}

include ha

theorem test_sound (hy : Least b) (h : test a b k (price b) = true) : len b ≤ k := by
  refine (search ha).test_sound (budget := k) (b := b) (t := price b) ?_ ?_
  · simp only [search]
    exact hy
  · simp only [search]
    exact h

theorem solves_sound (h : solves a b k d = true) : len b ≤ k :=
  (search ha).solves_sound (budget := k) (b := b) (depth := d) h

end UnitriangularModularDiameter.Exact.ModEightBall
