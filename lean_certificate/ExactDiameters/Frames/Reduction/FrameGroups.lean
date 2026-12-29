module

public import ExactDiameters.Frames.Models.FrameMinimal

/-! # Completeness of the two inverse endpoint tests -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q : ℕ} {E : Type} {o : Ops k q E} {ps : Plans k q E}
    {b y : E} {p : Lift k E}

private theorem lookup (gs : List (Ends q)) (f : Ends q → List ℕ) (g : Ends q) :
    let v := gs.map fun x => (x,f x)
    (match v.find? (fun p => p.1 == g) with
      | some p => p.2
      | none => f g) = f g := by
  dsimp only
  split
  · rename_i p he
    have hh := List.find?_some he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    have hx : x = g := eq_of_beq hh
    subst x
    rfl
  · rfl

theorem groups_eq {u : ℕ} (hu : u < width k q) :
    atV (groups o ps p) u =
      ((List.range (width k q)).filter (inverseRow o ps p)).filter
        (fun r => atV (allowed ps p u) (corner o p r)) := by
  dsimp only [groups]
  rw [atV_ofFn _ hu,atV_ofFn _ hu]
  exact lookup _ _ _

namespace Model

variable (M : Model o)

include M

theorem inv_twice (b : E) : o.inv (o.inv b) = b := by
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  rw [M.inverse, M.inverse, inv_inv]

theorem inv_product (he : o.mul p.build (o.inv b) = y) :
    o.inv y = o.mul b (o.inv p.build) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  rw [← he,M.inverse,M.product,M.product,M.inverse,M.inverse,mul_inv_rev,inv_inv]

theorem tail_lt (p : Lift k E) (h : ℕ) : tail o p h < width k q := by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr
  rw [width,←pow_succ]
  exact M.col_lt _

theorem groups_mem (hy : Minimal o ps y) (hb : o.col b = 0)
    (he : o.mul (get ps (o.col y)).build (o.inv b) = y) :
    let v := get ps (o.col y)
    o.row b ∈ atV (groups o ps v) (tail o v (o.block b)) := by
  let v := get ps (o.col y)
  dsimp only
  rw [groups_eq (M.tail_lt _ _),List.mem_filter,List.mem_filter,List.mem_range]
  refine ⟨⟨M.row_lt b,?_⟩,?_⟩
  · dsimp only [inverseRow]
    rw [M.inverse_row hb, ← M.inv_product he]
    exact decide_eq_true hy.2.2
  · have hc : corner o v (o.row b) < q+1 := Nat.mod_lt _ (Nat.succ_pos _)
    rw [allowed,atV_ofFn _ hc]
    apply decide_eq_true
    have h := hy.1
    rw [M.inv_product he, M.split_end hb] at h
    exact h

end Model

end UnitriangularModularDiameter.Exact.Frames
