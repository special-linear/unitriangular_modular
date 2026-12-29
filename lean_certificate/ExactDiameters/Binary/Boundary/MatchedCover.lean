module

public import ExactDiameters.Binary.Boundary.MatchedHits
public import ExactDiameters.Binary.Tower.DuoReach

/-! # Diameter bound from the matched row, column and corners -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Matched
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {keys : List ℕ} {a : ByteArray} {p q l j r s t d : ℕ}

theorem reflected_code (b : Wide) :
    code (wall11 (mirror11 b)) (b.w &&& 1) = last (mirror11 b) := by
  have h := read (mirror11 b)
  rw [(wall11_flip _).2] at h
  exact h

theorem inverse_corner (b : Wide) :
    (inverse11 b).w &&& 1 = b.w &&& 1 ^^^ correction (wall11 b) (wall11 (mirror11 (inverse11 b))) := by
  apply top
  have he : value11 ⟨0,0,0⟩ = value11 (inverse11 b) * value11 b := by
    rw [neutral11,value11_inverse,inv_mul_cancel]
  exact (product_last11 he).symm

theorem no_match (ha : labels a = true) (guard : Guard11 keys t) {b : Wide} (hb : Missing keys b) :
    assess a keys (suite p q l j r s) t (inner11 b) (inverse9 (inner11 b))
      (wall11 b) (wall11 (inverse11 b)) (wall11 (mirror11 b))
      (wall11 (mirror11 (inverse11 b))) (b.w &&& 1) ((inverse11 b).w &&& 1) ≠ true := by
  have hflip : last (dual11 (inverse11 b)) = last (mirror11 b) := by
    apply same_column11
    apply matrix_injective
    rw [dual11,value11_mirror,value11_inverse,value11_inverse,inv_inv,value11_mirror]
  intro h
  rw [assess,read,reflected_code,read,reflected_code,← inner11_inv,← hflip] at h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have hl := double11_sound (g := b) (t := q) (tries := s) (k := 64) ha h
    have hu : 65 ≤ length11 b := hb.1.1
    omega
  have hm := missing_congr (rebuild11 b).symm hb
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have hl := test11_sound ha h
    have hu : 65 ≤ length11 (frame11 (inner11 b) (wall11 b) (wall11 (mirror11 b))
      (b.w &&& 1)) := hm.1.1
    omega
  exact reject11 (limit := j) ha guard hm h

theorem upper_sound (ha : labels a = true)
    (test : upper a keys (suite p q l j r s) t d = true) (guard : Guard11 keys t) :
    Covers 10 2 65 keys := by
  apply top_cover
  classical
  intro y hy
  have ex : ∃ n, ∃ b, Missing keys b ∧ (inner11 b).toNat = n := ⟨_,y,hy,rfl⟩
  obtain ⟨b,hb,he⟩ := Nat.find_spec ex
  have least (x : Wide) (hx : Missing keys x) : inner11 b ≤ inner11 x :=
    UInt64.le_iff_toNat_le.mpr (he.le.trans (Nat.find_min' ex ⟨x,hx,rfl⟩))
  have hi := missing_inv hb
  have hm := missing_mirror hb
  have hn := missing_mirror hi
  have hs := least _ hn
  have hf := least _ hm
  have hu := least _ hi
  rw [inner11_reflect,inner11_inv] at hs
  rw [inner11_reflect] at hf
  rw [inner11_inv] at hu
  have ai := limited11 guard hi
  have am := limited11 guard hm
  have an := limited11 guard hn
  rw [inner11_inv] at ai
  rw [inner11_reflect,(wall11_flip _).1,(wall11_flip _).2] at am
  rw [inner11_reflect,inner11_inv,(wall11_flip _).1,(wall11_flip _).2] at an
  have hw (x : Wide) : (wall11 x).toNat < count true :=
    UInt64.lt_iff_toNat_lt.mp (wall11_lt x)
  obtain ⟨hx,hl⟩ := inner11_dense b
  have hp := (odd b).trans (odd11 hb.1)
  apply no_match (p := p) (q := q) (l := l) (j := j) (r := r) (s := s) ha guard hb
  exact all_hit test hx (UInt64.lt_iff_toNat_lt.mp hl) hf hu hs
    (hw b) (hw (inverse11 b)) (hw (mirror11 b)) (hw (mirror11 (inverse11 b)))
    (wall11_inv b) (wall11_reflect_inv b) (single_bit _) (single_bit _)
    (limited11 guard hb) ai am an hp (inverse_corner b)

end Matched

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
