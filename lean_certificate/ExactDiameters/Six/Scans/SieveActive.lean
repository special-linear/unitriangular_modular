module

public import SixSieve
public import ExactDiameters.Six.Chart.FoldedCover

/-! # Threshold and parity filtering for a complete block of rows -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Sieve

set_option autoImplicit false

open Bits

variable {q target t h r cap : ℕ} {a : ByteArray} {c : Chart}

theorem reaches_of_slot {k off j n : ℕ} (hj : j < n) (hu : k ≤ dist a (off+j)) :
    reaches a k off n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [reaches, Bool.or_eq_true, decide_eq_true_eq]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
    · exact Or.inl hu
    · exact Or.inr (ih hl)

theorem possible_of_eligible {b : E q} (ha : valid q c a cap = true) (hb : col b = 0)
    (he : eligible q c a target t (block b) (row b) = true) :
    atN (possible c a (target-t)) (address c (block b)).id = true := by
  rw [valid, Bool.and_eq_true] at ha
  obtain ⟨hi,hj,_⟩ := reduce_chart ha.1 b hb
  rw [possible,atN_ofFn _ hi]
  apply reaches_of_slot hj
  exact Nat.sub_le_iff_le_add.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp he).1)

theorem above_eq (k off : ℕ) (rs : Array ℕ) (size start n : ℕ) (acc : Mask) :
    above a k off rs size start n acc =
      packMask (fun r => decide (r < size) && decide (k ≤ dist a (off+rs[r]!))) start n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => rw [above, packMask, ih]

private theorem stripes : ∀ i : Fin 64,
    hit 0xffffffffffffffff i.val = true ∧
    hit 0x5555555555555555 i.val = decide (i.val%2 = 0) ∧
    hit 0xaaaaaaaaaaaaaaaa i.val = decide (i.val%2 = 1) := by decide

private theorem parity_shift (hm : 2 ∣ q+1) (h r : ℕ) :
    shade (join q h r) = (shade (join q h 0) + r)%2 := by
  have add (x y : R q) : (x+y).val % 2 = (x.val + y.val) % 2 := by
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ hm]
  have add' (x y : R q) : (x+y).val % 2 = (x.val % 2 + y.val % 2) % 2 := by
    rw [add, Nat.add_mod]
  have hd : (head (q := q) r).val % 2 = r%2 := Nat.mod_mod_of_dvd _ hm
  have hz : (head (q := q) 0).val = 0 := Nat.zero_mod _
  simp only [shade,join,add',hd,hz]
  omega

theorem parity_hit (he : eligible q c a target t h r = true) :
    hit (parityMask q target t h) (r%64) = true := by
  obtain ⟨hall,hev,hod⟩ := stripes ⟨r%64,by omega⟩
  have he' : (q+1)%2 = 1 ∨ (shade (join q h r) + t)%2 = target%2 := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp he).2
  rw [parityMask]
  split
  · exact hall
  rename_i hodd
  rw [beq_iff_eq] at hodd
  have hpar := he'.resolve_left hodd
  rw [parity_shift (by omega : 2 ∣ q+1)] at hpar
  split
  · rename_i h0
    rw [beq_iff_eq] at h0
    exact hev.trans (decide_eq_true (by dsimp only; omega))
  · rename_i h1
    rw [beq_iff_eq] at h1
    exact hod.trans (decide_eq_true (by dsimp only; omega))

def selected (q : ℕ) (c : Chart) (a : ByteArray) (target t h r : ℕ) : Chunk :=
  let ad := address c h
  piece a (target-t) (ad.id*c.rows.size) c.ranks[ad.mask]! (width q)
    (parityMask q target t h) (r/64)

theorem selected_hit (hr : r < width q) (he : eligible q c a target t h r = true) :
    hit (selected q c a target t h r).bits (r%64) = true := by
  have hi : r%64 < 64 := Nat.mod_lt _ (by decide)
  have hh (n : ℕ) (hn : r%64 < n) :
      hit (above a (target-t) ((address c h).id*c.rows.size) c.ranks[(address c h).mask]!
        (width q) (64*(r/64)) n 0) (r%64) = true := by
    rw [above_eq, packed _ _ _ _ hi, ite_eq_left hn, show 64*(r/64)+r%64 = r by omega,
      decide_eq_true hr, Bool.true_and]
    apply decide_eq_true
    exact Nat.sub_le_iff_le_add.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp he).1)
  dsimp only [selected,piece]
  rw [inter,parity_hit he,Bool.true_and]
  exact hh 64 hi

theorem selected_mem (hr : r < width q) (he : eligible q c a target t h r = true) :
    selected q c a target t h r ∈ active q c a target t h := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨r/64,List.mem_range.mpr (chunk_lt hr),rfl⟩,
    bne_iff_ne.mpr (ne_zero (selected_hit hr he))⟩

end UnitriangularModularDiameter.Exact.FoldedSix.Sieve
