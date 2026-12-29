module

public import ExactDiameters.Binary.Tower.MaskSound

/-! # Completeness of the boundary lists -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {large : Bool} {v r a b z w h u m : W} {t : Nat}

theorem chosen (hv : v.toNat < count large) (hz : z < 2)
    (hs : limited large t h v r z = true) :
    v.toNat ∈ (getPanel large (panels large t) h).choices := by
  have hn := nonzero_bit (gated hv hz hs)
  rw [panel_eq] at hn ⊢
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hv,?_⟩
  rw [bne_iff_ne]
  intro he
  apply hn
  simp only [enabled,panel,he,UInt64.zero_and]

private theorem insert_mem {α β : Type} (f : List α → β → List α) (x : α)
    (l : List β) (start : List α)
    (keep : ∀ a i, x ∈ a → x ∈ f a i)
    (put : ∃ j ∈ l, ∀ a, x ∈ f a j) : x ∈ l.foldl f start := by
  have stays (ys : List β) (a : List α) (ha : x ∈ a) : x ∈ ys.foldl f a := by
    induction ys generalizing a with
    | nil => exact ha
    | cons y ys ih => exact ih _ (keep _ y ha)
  obtain ⟨j,hj,h⟩ := put
  induction l generalizing start with
  | nil => contradiction
  | cons i l ih =>
    rcases List.mem_cons.mp hj with rfl|hs
    · exact stays l _ (h start)
    · exact ih _ hs

theorem collected (hv : v.toNat < count large) (ha : a.toNat < count large)
    (he : a = applyCol u v) (hz : z < 2) (hw : w < 2)
    (hd : limited large t h v r z = true) (hb : limited large t u a b w = true) :
    ∃ x ∈ collect large (panels large t) h u, x.v = v ∧ x.a = a ∧
      hasBit x.direct (slot r z) = true ∧ hasBit x.back (slot b w) = true := by
  have hh := gated hv hz hd
  have hi := gated ha hw hb
  refine ⟨⟨v,a,_,_⟩,?_,rfl,rfl,hh,hi⟩
  unfold collect
  apply insert_mem
  · intro l i hl
    dsimp only
    split
    · exact hl
    split
    · exact hl
    exact List.mem_cons_of_mem _ hl
  · refine ⟨v.toNat,chosen hv hz hd,?_⟩
    intro l
    dsimp only
    simp only [Nat.toUInt64,UInt64.ofNat_toNat,← he,beq_iff_eq,
      nonzero_bit hh,nonzero_bit hi,↓reduceIte]
    exact List.mem_cons_self

theorem option_present (hz : z < 2) (hh : hasBit m (slot r z) = true) :
    (r &&& 7).toNat ∈ options m := by
  have he : (eraseCorner m).toNat < 256 := UInt64.lt_iff_toNat_lt.mp (erase_lt m)
  have hr : (r &&& 7).toNat < 8 := UInt64.lt_iff_toNat_lt.mp (three_lt r)
  rw [options,activeIds,vec_access _ he]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hr,?_⟩
  simp only [Nat.toUInt64,UInt64.ofNat_toNat]
  exact erase_hit m r z hz hh

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
