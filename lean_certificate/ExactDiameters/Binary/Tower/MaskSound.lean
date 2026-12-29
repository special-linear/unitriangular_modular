module

public import ExactDiameters.Binary.Tower.MaskBits

/-! # Coverage of the eight shifts by a column panel -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 350000
set_option maxRecDepth 4096

variable {large : Bool} {v r z h x : W} {t i k : Nat}

theorem vec_access {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (hi : i < n) :
    (Vector.ofFn f).toArray[i]! = f ⟨i,hi⟩ := by
  simp [getElem!_pos,hi]

private theorem member_bit {l : List Nat} (h : i ∈ l) (a : W) :
    hasBit (l.foldl (fun u j => u ||| setBit j.toUInt64) a) i.toUInt64 = true := by
  have keep (l : List Nat) (u : W) (hu : hasBit u i.toUInt64 = true) :
      hasBit (l.foldl (fun v j => v ||| setBit j.toUInt64) u) i.toUInt64 = true := by
    induction l generalizing u with
    | nil => exact hu
    | cons j l ih => exact ih _ (bit_or_left _ _ _ hu)
  induction l generalizing a with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact keep l _ (bit_present a i.toUInt64)
    · exact ih h _

theorem shade_hit (hz : z < 2) {i : W} (h :
    t ≤ getCost large (offset large i) +
      getCost large ((x <<< (1 : W)) ||| (z ^^^ mixBit (r &&& i)))) :
    hasBit (shadeMask large t i x) (slot r z) = true := by
  let a := slot r z
  have ha : a.toNat < 16 := UInt64.lt_iff_toNat_lt.mp (slot_lt r z hz)
  have he : a.toNat.toUInt64 = slot r z := UInt64.ofNat_toNat
  rw [← he]
  apply member_bit
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ha,?_⟩
  rw [decide_eq_true_eq,he,slot_eq _ _ _ hz]
  exact h

theorem tail_in_range (large : Bool) (h i : W) (hv : v.toNat < count large) :
    (addTail v (tail1 large h) (tail2 large h) (tail3 large h) i).toNat < count large := by
  cases large
  · exact UInt64.lt_iff_toNat_lt.mp (tail_bound10 h v i (UInt64.lt_iff_toNat_lt.mpr hv))
  · exact UInt64.lt_iff_toNat_lt.mp (tail_bound11 h v i (UInt64.lt_iff_toNat_lt.mpr hv))

theorem shifted_hit (hv : v.toNat < count large) (hz : z < 2)
    (hs : limited large t h v r z = true) (j : Fin 8) :
    hasBit (readMask large (stencil large t) j.val
      (addTail v (tail1 large h) (tail2 large h) (tail3 large h) j.val.toUInt64))
      (slot r z) = true := by
  have hh := of_decide_eq_true (List.all_eq_true.mp hs j (List.mem_finRange j))
  rw [readMask,stencil,vec_access _ j.isLt,vec_access _ (tail_in_range large h _ hv)]
  simp only [Nat.toUInt64,UInt64.ofNat_toNat]
  exact shade_hit hz hh

theorem panel_index_lt (large : Bool) (h : W) : panelIndex large h < panelCount large := by
  cases large
  · exact UInt64.lt_iff_toNat_lt.mp (largest2 h)
  · exact UInt64.lt_iff_toNat_lt.mp (largest1 h)

theorem panel_eq (large : Bool) (t : Nat) (h : W) :
    getPanel large (panels large t) h =
      panel large (stencil large t) (panelIndex large h).toUInt64 := by
  rw [getPanel,panels,vec_access _ (panel_index_lt large h)]

theorem gated (hv : v.toNat < count large) (hz : z < 2)
    (hs : limited large t h v r z = true) :
    hasBit (enabled large (getPanel large (panels large t) h) (tail3 large h) v)
      (slot r z) = true := by
  obtain ⟨ha,hb⟩ := pivot_eq large h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := tail_change large h v
  have hw : (v ^^^ tail3 large h).toNat < count large :=
    h4 ▸ tail_in_range large h 4 hv
  rw [enabled,panel_eq]
  simp only [panel,vec_access _ hv,vec_access _ hw,Nat.toUInt64,UInt64.ofNat_toNat,four,ha,hb]
  refine bit_and_both _ _ _ ?_ ?_
  · refine bit_and_both _ _ _ (bit_and_both _ _ _ (bit_and_both _ _ _ ?_ ?_) ?_) ?_
    · rw [← h0]; exact shifted_hit hv hz hs 0
    · rw [← h1]; exact shifted_hit hv hz hs 1
    · rw [← h2]; exact shifted_hit hv hz hs 2
    · rw [← h3]; exact shifted_hit hv hz hs 3
  · refine bit_and_both _ _ _ (bit_and_both _ _ _ (bit_and_both _ _ _ ?_ ?_) ?_) ?_
    · rw [← h4]; exact shifted_hit hv hz hs 4
    · rw [← h5]; exact shifted_hit hv hz hs 5
    · rw [← h6]; exact shifted_hit hv hz hs 6
    · rw [← h7]; exact shifted_hit hv hz hs 7

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
