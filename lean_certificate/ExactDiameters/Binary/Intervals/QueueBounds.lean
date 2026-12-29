module

public import ExactDiameters.Binary.Intervals.IntervalBounds
public import BinaryBatches
public import ExactDiameters.CompactMasks
public import ExactDiameters.Binary.Tower.MaskSound
import Std.Tactic.BVDecide

/-! # Equivalence of the compact scan and coverage by adjacent subintervals -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Fast

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private theorem pair_eq (p : Bool) (x y : Edge) :
    (openPair p x y == 0) = (!Matched.parity p x y ||
      Matched.backMask x y == 0 || compatible x y == 0) := by
  cases x
  cases y
  cases p <;>
    simp only [openPair,eitherCorner,compatible,Matched.backMask,Matched.parity,bit,
      Nat.toUInt64,show UInt64.ofNat 8 = 8 from rfl,↓reduceIte,Bool.false_eq_true] <;> bv_decide

private theorem check_eq (f : Matched.Action) (h u : W) (p : Bool) (x y : Edge) :
    check f h u p x y = Matched.check f h u p x y := by
  rw [check,pair_eq,Matched.check,Bool.or_self_left]

private theorem order_eq (m n : W) :
    order.toArray[joinCode m n]! =
      (options m).flatMap (fun i => (options n).map fun j => i+8*j) := by
  have hm : (eraseCorner m).toNat < 256 := UInt64.lt_iff_toNat_lt.mp (erase_lt m)
  have hn : (eraseCorner n).toNat < 256 := UInt64.lt_iff_toNat_lt.mp (erase_lt n)
  have hj : joinCode m n < 65536 := by unfold joinCode; omega
  have hi : joinCode m n % 256 = (eraseCorner m).toNat := by unfold joinCode; omega
  have hk : joinCode m n / 256 = (eraseCorner n).toNat := by unfold joinCode; omega
  rw [order,vec_access _ hj]
  simp only [hi,hk,options,activeIds,vec_access _ hm,vec_access _ hn]

private theorem read_mask (f : UInt8 → W) (hf : f 0 = 0) (a : ByteArray) (i : Nat) :
    ((a.data.map (fun v => (f v).toNat))[i]!).toUInt64 = f a[i]! := by
  by_cases h : i < a.size
  · simp [getElem!_pos, h, Nat.toUInt64]
    <;> rfl
  · have hg : ¬ i < a.data.size := h
    rw [getElem!_neg _ _ (by simpa using hg),getElem!_neg a i h]
    exact hf.symm

private theorem restore_mask (p : Small) (c v : W) :
    mask p c v = Tiles.mask (restore p) c v := by
  simp only [mask,Tiles.mask,restore,read_mask firstMask rfl,read_mask secondMask rfl]

private theorem same_tile {p q : Tiles.Tile} (ha : p.first = q.first)
    (hb : p.second = q.second) (hc : p.choices = q.choices) : p = q := by
  cases p
  cases q
  simp_all

private theorem tile_eq (h : W) :
    restore ((smallTiles 15)[panelIndex true h]!) =
      (Tiles.cache true 15)[panelIndex true h]! := by
  have hi := panel_index_lt true h
  have hv := valid_tables
  simp only [exactMasks,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at hv
  have he := hv _ hi
  simp only [smallTiles,Tiles.cache,getElem!_pos,Array.size_ofFn,hi,Array.getElem_ofFn]
  exact same_tile he.1 he.2 rfl

private theorem choices_eq (h : W) :
    ((smallTiles 15)[panelIndex true h]!).choices =
      ((Tiles.cache true 15)[panelIndex true h]!).choices :=
  by simp [smallTiles,Tiles.cache,panel_index_lt,getElem!_pos,reduce]

private theorem buckets_eq (h u : W) :
    tinyBuckets (smallTiles 15) h u = Stream.buckets true (Tiles.cache true 15) h u := by
  simp only [tinyBuckets,Stream.buckets,choices_eq,restore_mask,tile_eq]

private theorem held_eq (a : ByteArray) (keys : List Nat) (b : Tests) (t : Nat) :
    held a keys b t = Matched.assess a keys b t := by rfl

/-- The compiled final test checks exactly the same boundary pairs. -/
theorem cached_eq (a : ByteArray) (keys : List Nat) (b : Tests) :
    cached a keys b 15 = Intervals.last a keys b 15 := by
  unfold cached Intervals.last
  apply congrArg Intervals.Batch.mk
  funext i
  simp only [smallAt,smallRun,smallCombine,Stream.outerAt,Stream.scan,Stream.run,
    Stream.combine,↓reduceIte,buckets_eq,choices_eq,restore_mask,tile_eq,order_eq,
    List.all_flatMap,List.all_map,Function.comp_def,check_eq,held_eq]

end Fast

namespace Intervals

/-- Recover any one matrix index from its subinterval by integer division. -/
theorem of_queue {p : Batch} {n w c j d : Nat} (h : queue p n w c j = true)
    (hw : 0 < w) : part p n (c * w) d j = true := by
  simp only [queue, collected, List.all_map, List.all_eq_true, List.mem_range,
    Function.comp_apply, Task.spawn] at h
  apply Slices.of_points
  intro i lo hi
  rw [← Nat.mul_assoc] at lo hi
  have hl : j*c ≤ i/w := (Nat.le_div_iff_mul_le hw).mpr lo
  have hu : i/w < j*c+c := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.add_mul]; exact hi)
  have he := h (i/w-j*c) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  have hend : i < i/w*w+w := by
    have hr := Nat.mod_lt i hw
    have hm := Nat.mod_add_div i w
    rw [Nat.mul_comm]
    omega
  exact Slices.spec (p := fun v => p.test (v * 257 % n)) (s := i/w*w) (n := w) (d := 0)
    he i (Nat.div_mul_le_self i w) hend

/-- Each of eight groups contains 512 consecutive pieces of size 2^24. -/
theorem last_group {a : ByteArray} {keys : List Nat} {b : Tests} {j : Nat}
    (h : queue (Fast.cached a keys b 15) 68719476736 16777216 512 j = true) :
    part (last a keys b 15) 68719476736 8589934592 3 j = true := by
  rw [Fast.cached_eq] at h
  exact of_queue h (by decide)

end Intervals

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
