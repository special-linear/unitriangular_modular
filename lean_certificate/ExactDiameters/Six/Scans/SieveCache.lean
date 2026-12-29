module

public import ExactDiameters.Six.Scans.SieveOrbit

/-! # Soundness of the cached intersection for each allowed set of corners -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Sieve

set_option autoImplicit false

open Bits Fin.CommRing

variable {q h r : ℕ} {a : ByteArray} {c : Chart} {ps : Plans q} {b y : E q} {x : Choice q}

private theorem lookup (gs : List Mask) (f : Mask → Masks q) (g : Mask) :
    let v := gs.map fun k => (k,Gate.mk k (f k))
    (match v.find? (fun p => p.1 == g) with
      | some p => p.2
      | none => ⟨g,f g⟩) = Gate.mk g (f g) := by
  dsimp only
  split
  · rename_i p he
    have hh := List.find?_some he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    have hk : k = g := eq_of_beq hh
    subst k
    rfl
  · rfl

theorem cache_eq (x : Choice q) {i : ℕ} (hi : i < width q) :
    atN (cache x) i =
      Gate.mk (atN x.gate i) (maskRows x (firstMasks x) (atN x.gate i)) := by
  unfold cache
  dsimp only
  rw [atN_ofFn _ hi]
  exact lookup _ _ _

theorem first_hit (hx : x = prepare ps a (col y)) (hb : col b = 0)
    (hy : Minimal ps y) (hr : Reduced y) (hp : col (get ps (col y)).build = col y)
    (he : mul (get ps (col y)).build (inv b) = y) :
    hit (atN (firstMasks x) (row b / 64)) (row b % 64) = true := by
  have hi : row b % 64 < 64 := Nat.mod_lt _ (by decide)
  have he' : x.p = get ps (col y) := by rw [hx]; rfl
  rw [firstMasks, atN_ofFn _ (chunk_lt (row_lt b)), inter, mask_hit hx hb hy he,
    Bool.true_and, packed _ _ _ _ hi, ite_eq_left hi]
  dsimp only
  rw [show 64*(row b / 64) + row b%64 = row b by omega, he']
  exact reduced_first hr hp he

theorem common_hit {f : Masks q} {g : Mask} (hr : r < width q)
    (hm : hit (atN f (r/64)) (r%64) = true)
    (hg : (g &&& ((1 : Mask) <<< (atN x.z r).toUInt64)) ≠ 0) :
    hit (atN (maskRows x f g) (r/64)) (r%64) = true := by
  have hi : r%64 < 64 := Nat.mod_lt _ (by decide)
  rw [maskRows, atN_ofFn _ (chunk_lt hr)]
  dsimp only
  rw [ite_eq_right (mt beq_iff_eq.mp (ne_zero hm)), inter, hm, Bool.true_and,
    packed _ _ _ _ hi, ite_eq_left hi, show 64*(r/64) + r%64 = r by omega, decide_eq_true hr,
    Bool.true_and]
  exact bne_iff_ne.mpr hg

theorem last_eq (p : Lift q) (h : ℕ) :
    last (join q h 0) (inv p.build) = tail p h := by
  simp only [last,tail,suffix,mul,join,zero,zero_add]

theorem cached_hit (hq : q+1 ≤ 64) (hx : x = prepare ps a (col y)) (hb : col b = 0)
    (hy : Minimal ps y) (hr : Reduced y) (hp : col (get ps (col y)).build = col y)
    (he : mul (get ps (col y)).build (inv b) = y) :
    let g := atN (cache x) (last (join q (block b) 0) (inv x.p.build))
    g.allowed ≠ 0 ∧ hit (atN g.rows (row b / 64)) (row b % 64) = true := by
  have hu : tail x.p (block b) < width q := suffix_lt _
  have hz := gate_hit (c := (default : Chart)) hq hx hb hy he
  dsimp only
  rw [last_eq, cache_eq x hu]
  exact ⟨ne_zero hz.2, common_hit (row_lt b) (first_hit hx hb hy hr hp he)
    (singleton_ne_zero hz.1 hz.2)⟩

theorem core_eq {p : Lift q} (he : mul p.build (inv b) = y) :
    core (join q (block b) 0) (inv p.build) = block (inv y) := by
  rw [← he, inv_mul, inv_twice]
  simp only [core,block,join,mul,head_push,drop_push]

end UnitriangularModularDiameter.Exact.FoldedSix.Sieve
