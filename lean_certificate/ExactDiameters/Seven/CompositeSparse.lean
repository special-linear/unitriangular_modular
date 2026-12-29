module

public import ExactDiameters.Seven.StackCoordinates
public import CompositeStack

/-! # The two sparse inverse endpoint tests for an embedded block -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

variable {q t depth : ℕ} {ps : Table q} {accept : E q → Bool} {v y : E q}

theorem direct_sound (hy : Minimal (ops q) ps y) (hn : normal q (col y) = col y)
    (ht : (get ps (col y)).word.length = t) (hv : col v = 0)
    (he : mul (get ps (col y)).build (inv v) = y)
    (h : direct ps accept t depth = true) : accept y = true := by
  let p := get ps (col y)
  have hc : col y ∈ candidates (ops q) ps t := by
    simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    exact ⟨col_lt y,hn,ht⟩
  have hr : row v ∈ atV (groups (ops q) ps p)
      (endCol (join q (block v) 0) (inv p.build) / (q+1)) := by
    rw [endCol_eq]
    exact (model q).groups_mem (b := v) hy hv he
  rw [direct] at h
  have hh := Slices.spec h (block v) (Nat.zero_le _) (by simpa using block_lt v)
  have hu := List.all_eq_true.mp hh _ (List.mem_map.mpr ⟨_,hc,rfl⟩)
  have hw := List.all_eq_true.mp hu (row v) hr
  change rowCase ps accept (get ps (col y)) (block v) (row v) = true at hw
  simp only [rowCase,join_eta hv,he,Bool.or_eq_true,decide_eq_true_eq] at hw
  exact hw.resolve_left hy.2.1.not_gt

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
