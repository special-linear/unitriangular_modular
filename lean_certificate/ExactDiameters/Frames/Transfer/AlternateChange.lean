module

public import ExactDiameters.Frames.Transfer.AlternateOrder

/-! # The residual under a change of column lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

set_option autoImplicit false

variable {k q t target radius split cap limit bound j i : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {b y : E} {c : Chart} {a : ByteArray} {u : Arithmetic E}
    {ws : Paths k q E} {visit : Visit k E} {f : E → Bool} {ts : List ℕ}
    (M : Model o)

include M in
theorem other_product (hu : Agrees o u) (p : Lift k E)
    (he : o.mul p.build (o.inv b) = y) (x : Cut k E) :
    o.mul b (change o u p x).delta = o.inv (o.mul x.clear y) := by
  have hh : o.inv y = o.mul b (o.inv p.build) := M.inv_product (p := p) he
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  rw [change,hu.mul,M.product,M.product,← mul_assoc,← M.product,← hh,
    M.inverse,M.inverse,M.inverse,M.product,mul_inv_rev]

include M in
theorem address_changed (hu : Agrees o u) (p : Lift k E) (x : Cut k E) :
    let l := lookup u c (o.join (o.block b) 0) (change o u p x)
    atRow c l.slot (atV l.shift (o.row b)) = index c (o.block (o.mul b (change o u p x).delta))
      (o.row (o.mul b (change o u p x).delta)) := by
  dsimp only [lookup,change,index]
  rw [atV_ofFn _ (M.row_lt b),hu.block,hu.row,M.block_mul,M.row_mul]

theorem changed_cost (hu : Agrees o u) (ha : valid o c a cap = true)
    (p : Lift k E) (hb : o.col b = 0) (he : o.mul p.build (o.inv b) = y)
    (x : Cut k E) (hx : M.len x.clear ≤ x.cost) (hz : o.col (change o u p x).delta = 0)
    (h : less c a bound (o.row b)
      (lookup u c (o.join (o.block b) 0) (change o u p x)) = true) : M.len y < bound := by
  rw [less,decide_eq_true_eq,address_changed M hu p x] at h
  change x.cost + estimate o c a (o.mul b (change o u p x).delta) < bound at h
  have hh := M.subgroup_bound ha _ (M.mul_zero hb hz)
  have hl : M.len y ≤ M.len x.clear + M.len (o.mul x.clear y) := M.enc.undo_le _ _
  rw [other_product M hu p he] at h hh
  rw [M.len_inv] at hh
  omega

theorem branch_cost (ps : Plans k q E) (initial w : Path k) (v : ℕ) {x : Cut k E}
    (hx : x ∈ branches o ps initial v w) : M.len x.clear ≤ x.cost := by
  induction w generalizing initial v with
  | nil => simp [branches] at hx
  | cons t ts ih =>
    rw [branches,List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨s,_,he⟩ := List.mem_filterMap.mp hx
      dsimp only at he
      split at he
      · obtain rfl := Option.some.inj he
        exact M.run_le _
      contradiction
    exact ih _ _ hx

theorem alternate_cost [BEq E] {v : ℕ} {x : Cut k E}
    (hx : x ∈ alternatives o ps v) : M.len x.clear ≤ x.cost := by
  rw [alternatives,List.mem_append] at hx
  rcases hx with hx|hx <;>
    exact branch_cost M _ _ _ _ (compressed (List.mem_filter.mp hx).1)

theorem changes_sound [BEq E] (hu : Agrees o u) (ha : valid o c a cap = true)
    (hw : Realized M ws) (hb : o.col b = 0)
    (he : o.mul (get ps (o.col y)).build (o.inv b) = y)
    (h : (((prepare o u ps ws limit (o.col y)).moves.map
      (lookup u c (o.join (o.block b) 0))).any (less c a bound (o.row b))) = true) :
    M.len y < bound := by
  obtain ⟨l,hl,h⟩ := List.any_eq_true.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hv,hz⟩ := List.mem_filter.mp (List.mem_of_mem_take hv)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  have hl : M.len x.clear ≤ x.cost := by
    rcases List.mem_append.mp hx with hx|hx
    · exact (hw y _ hx).1
    split at hx
    · exact alternate_cost M hx
    contradiction
  exact changed_cost M hu ha _ hb he x hl
    (eq_of_beq (Bool.and_eq_true_iff.mp hz).1) h

end UnitriangularModularDiameter.Exact.Frames.Relay.Alternates
