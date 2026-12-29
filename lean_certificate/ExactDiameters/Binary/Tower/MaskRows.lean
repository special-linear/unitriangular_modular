module

public import ExactDiameters.Binary.Tower.MaskCollect

/-! # Crossing two complete lists of boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000

private def bin (x : Edge) : Nat := ((x.v &&& (7 : W)) ||| ((x.a &&& (7 : W)) <<< (3 : W))).toNat

private theorem bin_eq (x : Edge) :
    bin x = (x.v &&& (7 : W)).toNat + 8*(x.a &&& (7 : W)).toNat ∧ bin x < 64 := by
  have hv : (x.v &&& (7 : W)).toNat < 8 := UInt64.lt_iff_toNat_lt.mp (three_lt x.v)
  have ha : (x.a &&& (7 : W)).toNat < 8 := UInt64.lt_iff_toNat_lt.mp (three_lt x.a)
  simp only [bin,two_ids,UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_ofNat]
  omega

private def storeEdge (a : Array (List Edge)) (y : Edge) := a.modify (bin y) (y :: ·)

theorem table_mem {l : List Edge} {x : Edge} (h : x ∈ l) :
    x ∈ (table l)[(x.v &&& (7 : W)).toNat + 8*(x.a &&& (7 : W)).toNat]! := by
  obtain ⟨hb,hi⟩ := bin_eq x
  rw [← hb]
  have aux (l : List Edge) (a : Array (List Edge)) (ha : a.size = 64)
      (hx : x ∈ l ∨ x ∈ a[bin x]!) :
      x ∈ (l.foldl storeEdge a)[bin x]! := by
    induction l generalizing a with
    | nil => exact hx.resolve_left (by simp)
    | cons y l ih =>
      apply ih (storeEdge a y) (by simp [storeEdge,ha])
      have j : bin x < a.size := ha ▸ hi
      have j' : bin x < (storeEdge a y).size := by simpa [storeEdge] using j
      rw [getElem!_pos a (bin x) j] at hx
      rw [getElem!_pos (storeEdge a y) (bin x) j']
      simp only [storeEdge,Array.getElem_modify]
      rcases hx with hx|hx
      · rcases List.mem_cons.mp hx with rfl|hs
        · exact Or.inr (by simp)
        · exact Or.inl hs
      · right
        split
        · exact List.mem_cons_of_mem _ hx
        · exact hx
  exact aux l (Array.replicate 64 []) (by simp) (Or.inl h)

theorem accepts_hit {f : W → W → W → Bool} {x y : Edge} {z w : W}
    (hz : z < 2) (hw : w < 2)
    (hx : hasBit x.direct (slot y.v z) = true) (hy : hasBit y.direct (slot x.v z) = true)
    (hu : hasBit x.back (slot y.a w) = true) (hv : hasBit y.back (slot x.a w) = true)
    (ht : accepts f x y = true) : f x.v y.v z = true := by
  have hb := (agreement _ _ _ _ w hw hu hv).1
  obtain ⟨_,h,h0,h1⟩ := agreement _ _ _ _ z hz hx hy
  simp only [accepts,compatible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ht
  have ha := ht.resolve_left hb
  rcases h with rfl|rfl
  · exact ha.1.resolve_left (h0 rfl)
  · exact ha.2.resolve_left (h1 rfl)

theorem crossed {large : Bool} {t : Nat} {f : W → W → W → Bool}
    {h u j s v a r b z w : W}
    (hv : v.toNat < count large) (ha : a.toNat < count large)
    (hr : r.toNat < count large) (hb : b.toNat < count large)
    (ea : a = applyCol u v) (eb : b = applyCol s r) (hz : z < 2) (hw : w < 2)
    (hd : limited large t h v r z = true) (hi : limited large t u a b w = true)
    (hm : limited large t j r v z = true) (hn : limited large t s b a w = true)
    (ht : cross f (collect large (panels large t) h u) (collect large (panels large t) j s)
      = true) : f v r z = true := by
  obtain ⟨x,hx,ex,ax,hx₁,hx₂⟩ := collected hv ha ea hz hw hd hi
  obtain ⟨y,hy,ey,ay,hy₁,hy₂⟩ := collected hr hb eb hz hw hm hn
  rw [← ey] at hx₁
  rw [← ay] at hx₂
  rw [← ex] at hy₁
  rw [← ax] at hy₂
  have h₁ := List.all_eq_true.mp ht _ hx
  have h₂ := List.all_eq_true.mp h₁ _ (option_present hz hx₁)
  have h₃ := List.all_eq_true.mp h₂ _ (option_present hw hx₂)
  rw [← ex,← ey]
  exact accepts_hit hz hw hx₁ hy₁ hx₂ hy₂ (List.all_eq_true.mp h₃ _ (table_mem hy))

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
