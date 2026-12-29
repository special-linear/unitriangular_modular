module

public import ExactDiameters.Six.Scans.PackedWord

/-! # Finding all active slots in the compressed row table -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

open Bits Sieve

variable {q target t h r cap : ℕ} {a z : ByteArray} {c : Chart}

theorem reaches_of_slot {k off j n : ℕ} (hj : j < n) (hu : k ≤ upper z (off+j)) :
    reaches z k off n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [reaches, Bool.or_eq_true, decide_eq_true_eq]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
    · exact Or.inl hu
    · exact Or.inr (ih hl)

theorem possible_of_eligible {b : E q} (hz : coversLabels a z = true) (ha : valid q c a cap = true) (hb : col b = 0)
    (he : eligible q c a target t (block b) (row b) = true) :
    atN (possible c z (target-t)) (address c (block b)).id = true := by
  rw [valid, Bool.and_eq_true] at ha
  obtain ⟨hi,hj,_⟩ := reduce_chart ha.1 b hb
  rw [possible,atN_ofFn _ hi]
  apply reaches_of_slot hj
  apply le_trans _ (dist_le hz _)
  exact Nat.sub_le_iff_le_add.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp he).1)

theorem above_eq (k off : ℕ) (rs : Array ℕ) (size start n : ℕ) (acc : Mask) :
    above z k off rs size start n acc =
      packMask (fun r => decide (r < size) && decide (k ≤ upper z (off+rs[r]!))) start n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => rw [above, packMask, ih]

def selected (q : ℕ) (c : Chart) (a : ByteArray) (target t h r : ℕ) : Chunk :=
  let ad := address c h
  piece a (target-t) (ad.id*c.rows.size) c.ranks[ad.mask]! (width q)
    (parityMask q target t h) (r/64)

theorem selected_hit (hz : coversLabels a z = true) (hr : r < width q) (he : eligible q c a target t h r = true) :
    hit (selected q c z target t h r).bits (r%64) = true := by
  have hi : r%64 < 64 := Nat.mod_lt _ (by decide)
  have hh (n : ℕ) (hn : r%64 < n) :
      hit (above z (target-t) ((address c h).id*c.rows.size) c.ranks[(address c h).mask]!
        (width q) (64*(r/64)) n 0) (r%64) = true := by
    rw [above_eq, packed _ _ _ _ hi, ite_eq_left hn, show 64*(r/64)+r%64 = r by omega,
      decide_eq_true hr, Bool.true_and]
    apply decide_eq_true
    apply le_trans _ (dist_le hz _)
    exact Nat.sub_le_iff_le_add.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp he).1)
  dsimp only [selected,piece]
  rw [inter,parity_hit he,Bool.true_and]
  exact hh 64 hi

theorem selected_mem (hz : coversLabels a z = true) (hr : r < width q) (he : eligible q c a target t h r = true) :
    selected q c z target t h r ∈ active q c z target t h := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨r/64,List.mem_range.mpr (chunk_lt hr),rfl⟩,
    bne_iff_ne.mpr (ne_zero (selected_hit hz hr he))⟩

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
