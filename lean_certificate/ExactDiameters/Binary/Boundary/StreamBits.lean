module

public import BinaryStream
public import ExactDiameters.Binary.Boundary.InnerHits
import Std.Tactic.BVDecide

/-! # Reading the row stored in a bucket of the boundary scan -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Stream

set_option maxHeartbeats 450000
variable {wide : Bool} {v a r b z w h u m n : W} {t : Nat}

theorem unpacked (hv : v.toNat < count wide) (ha : a.toNat < count wide)
    (hz : z < 2) (hw : w < 2) (hd : hasBit m (slot r z) = true)
    (hb : hasBit n (slot b w) = true) :
    let y := edge (pack v a m n)
    y.v = v ∧ y.a = a ∧ hasBit y.direct (slot r z) = true ∧ hasBit y.back (slot b w) = true := by
  have hsize : count wide ≤ 512 := by cases wide <;> decide
  have hv' : v < 512 := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hv hsize)
  have ha' : a < 512 := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le ha hsize)
  simp only [edge,pack,Nat.toUInt64,UInt64.ofNat_toNat,hasBit,slot] at hd hb ⊢
  bv_decide

private theorem index_eq (v a : W) :
    place v a = (v &&& (7 : W)).toNat + 8*(a &&& (7 : W)).toNat ∧ place v a < 64 := by
  have hv : (v &&& (7 : W)).toNat < 8 := UInt64.lt_iff_toNat_lt.mp (three_lt v)
  have ha : (a &&& (7 : W)).toNat < 8 := UInt64.lt_iff_toNat_lt.mp (three_lt a)
  simp only [place,two_ids,UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_ofNat]
  omega

private theorem insert_mem (f : Array (List Nat) → Nat → Array (List Nat))
    (l : List Nat) (i j x : Nat) (hi : i ∈ l)
    (keep : ∀ ds k, ds.size = 64 → (f ds k).size = 64 ∧ (x ∈ ds[j]! → x ∈ (f ds k)[j]!))
    (give : ∀ ds, ds.size = 64 → x ∈ (f ds i)[j]!) :
    x ∈ (l.foldl f (Array.replicate 64 []))[j]! := by
  have aux (l : List Nat) (ds : Array (List Nat)) (hd : ds.size = 64)
      (hx : i ∈ l ∨ x ∈ ds[j]!) : x ∈ (l.foldl f ds)[j]! := by
    induction l generalizing ds with
    | nil => exact hx.resolve_left (by simp)
    | cons k ks ih =>
      apply ih (f ds k) (keep ds k hd).1
      rcases hx with hx|hx
      · rcases List.mem_cons.mp hx with he|hs
        · subst k
          exact Or.inr (give ds hd)
        exact Or.inl hs
      exact Or.inr ((keep ds k hd).2 hx)
  exact aux l _ (by simp) (Or.inl hi)

private theorem put_keeps {ds : Array (List Nat)} {x j : Nat} (hj : j < 64) (hs : ds.size = 64)
    (i b m n : W) :
    (put ds i b m n).size = 64 ∧ (x ∈ ds[j]! → x ∈ (put ds i b m n)[j]!) := by
  have hi : j < ds.size := hs ▸ hj
  have hi' : j < (put ds i b m n).size := by simpa [put] using hi
  refine ⟨by simp [put,hs],?_⟩
  rw [getElem!_pos ds _ hi,getElem!_pos (put ds i b m n) j hi']
  intro hx
  simp only [put,Array.getElem_modify]
  split
  · exact List.mem_cons_of_mem _ hx
  · exact hx

private theorem put_gives {ds : Array (List Nat)} (hs : ds.size = 64)
    (v a m n : W) : pack v a m n ∈ (put ds v a m n)[place v a]! := by
  have hi : place v a < (put ds v a m n).size := by simpa [put,hs] using (index_eq v a).2
  rw [getElem!_pos (put ds v a m n) (place v a) hi]
  simp [put,Array.getElem_modify]

theorem row_mem (hv : v.toNat < count wide) (ha : a.toNat < count wide)
    (he : a = applyCol u v) (hz : z < 2) (hw : w < 2)
    (hd : limited wide t h v r z = true) (hb : limited wide t u a b w = true) :
    ∃ i ∈ (buckets wide (Tiles.cache wide t) h u)[(v &&& 7).toNat + 8*(a &&& 7).toNat]!,
      (edge i).v = v ∧ (edge i).a = a ∧ hasBit (edge i).direct (slot r z) = true ∧
        hasBit (edge i).back (slot b w) = true := by
  have hh := gated hv hz hd
  have hi := gated ha hw hb
  refine ⟨_,?_,unpacked hv ha hz hw hh hi⟩
  rw [← (index_eq v a).1]
  simp only [buckets,Tiles.tile_eq,Tiles.mask_eq]
  rw [← Array.foldl_toList]
  apply insert_mem _ _ v.toNat _ _ (by simpa [Tiles.shrink] using chosen hv hz hd)
  · intro ds k hs
    split
    · exact ⟨hs,id⟩
    split
    · exact ⟨hs,id⟩
    exact put_keeps (index_eq v a).2 hs _ _ _ _
  · intro ds hs
    simp only [Nat.toUInt64,UInt64.ofNat_toNat,← he,beq_iff_eq,
      nonzero_bit hh,nonzero_bit hi,↓reduceIte]
    exact put_gives hs v a _ _

end Stream

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
