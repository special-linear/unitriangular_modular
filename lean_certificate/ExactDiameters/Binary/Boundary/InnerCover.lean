module

public import ExactDiameters.Binary.Boundary.InnerHits
public import ExactDiameters.Binary.Boundary.ChoicePass

/-! # Completeness of the matched scan inside a two-sided lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace InnerMatch

open Matched (code)

set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {keys ts : List ℕ} {a : ByteArray} {p q l j r s t d k u layers m : ℕ} {f : Key → Bool}

theorem reflected_code (b : Key) :
    code (wall10 (mirror b)) (b.v &&& 1) = col10 (mirror b) := by
  have h := read (mirror b)
  rw [(wall10_flip _).2] at h
  exact h

theorem inverse_corner (b : Key) :
    (inverse b).v &&& 1 = b.v &&& 1 ^^^ correction (wall10 b) (wall10 (mirror (inverse b))) := by
  apply top
  have he : decode ⟨0,0⟩ = decode (inverse b) * decode b := by
    rw [neutral10,decode_inverse,inv_mul_cancel]
  exact (product_last10 he).symm

theorem no_match (ha : labels a = true) (hk : 0 < k) (guard : Guard10 k f t)
    {b : Key} (hb : Open10 k f b) :
    assess a f (suite p q l j r s) k t d (inner10 b) (inverse9 (inner10 b))
      (wall10 b) (wall10 (inverse b)) (wall10 (mirror b))
      (wall10 (mirror (inverse b))) (b.v &&& 1) ((inverse b).v &&& 1) ≠ true := by
  have hflip : col10 (dual10 (inverse b)) = col10 (mirror b) := by
    apply same_column10
    apply matrix_injective
    rw [dual10,decode_mirror,decode_inverse,decode_inverse,inv_inv,decode_mirror]
  intro h
  rw [assess,read,reflected_code,read,reflected_code,← inner10_inv,← hflip] at h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have hl := double10_sound (g := b) (t := p) (tries := r) (k := k-1) ha h
    have hu : k ≤ len b := hb.1.1
    omega
  have hm := open10_congr (rebuild10 b).symm hb
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have hl := test_sound ha h
    have hu : k ≤ len (frame10 (inner10 b) (wall10 b) (wall10 (mirror b))
      (b.v &&& 1)) := hm.1.1
    omega
  exact reject10 (limit := l) (depth := d) ha guard hk hm h

theorem upper_sound (ha : labels a = true) (hk : 0 < k)
    (test : upper a f (suite p q l j r s) k t d layers = true) (guard : Guard10 k f t) :
    ∀ x, ¬Open10 k f x := by
  classical
  intro y hy
  have ex : ∃ n, ∃ b, Open10 k f b ∧ (inner10 b).toNat = n := ⟨_,y,hy,rfl⟩
  obtain ⟨b,hb,he⟩ := Nat.find_spec ex
  have least (x : Key) (hx : Open10 k f x) : inner10 b ≤ inner10 x :=
    UInt64.le_iff_toNat_le.mpr (he.le.trans (Nat.find_min' ex ⟨x,hx,rfl⟩))
  have hi := open10_inv hb
  have hm := open10_mirror hb
  have hn := open10_mirror hi
  have hs := least _ hn
  have hf := least _ hm
  have hu := least _ hi
  rw [inner10_reflect,inner10_inv] at hs
  rw [inner10_reflect] at hf
  rw [inner10_inv] at hu
  have ai := limited10 guard hi
  have am := limited10 guard hm
  have an := limited10 guard hn
  rw [inner10_inv] at ai
  rw [inner10_reflect,(wall10_flip _).1,(wall10_flip _).2] at am
  rw [inner10_reflect,inner10_inv,(wall10_flip _).1,(wall10_flip _).2] at an
  have hw (x : Key) : (wall10 x).toNat < count false :=
    UInt64.lt_iff_toNat_lt.mp (wall10_lt x)
  obtain ⟨hx,hl⟩ := inner10_dense b
  have hp := (odd b).trans (odd10 hb.1).symm
  apply no_match (p := p) (q := q) (l := l) (j := j) (r := r) (s := s) (d := d) ha hk guard hb
  exact all_hit test hx (UInt64.lt_iff_toNat_lt.mp hl) hf hu hs
    (hw b) (hw (inverse b)) (hw (mirror b)) (hw (mirror (inverse b)))
    (wall10_inv b) (wall10_reflect_inv b) (single_bit _) (single_bit _)
    (limited10 guard hb) ai am an hp (inverse_corner b)

theorem finish_cost (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (hg : Guard10 (65-t) (act11 a keys (suite p q l j r s) t) u)
    (test : upper a (act11 a keys (suite p q l j r s) t) (suite p q l j r s)
      (65-t) u d layers = true) : Guard11 keys (t+1) :=
  h.advance (by omega) (accept := assess11 a keys (suite p q l j r s) t)
    (fun _ hx => exclude11 ha h hx) (by
      intro x hx
      obtain ⟨y,hy,hy'⟩ := no_open10 (upper_sound ha (by omega) test hg) x hx
      exact ⟨y,hy,Families.send11 hy'⟩)

theorem advance_sound (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (range : ∀ i, 65-t-43 ≤ i → i < u → 0 < 65-t-i ∧ i ∈ ts)
    (check : advance a keys (suite p q l j r s) t u m d layers ts = true) :
    Guard11 keys (t+1) := by
  simp only [advance,install] at check
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp check
  refine finish_cost ha h ht ?_ hh
  refine choice_bounds (k := 65-t) (ts := ts) (m := m) (d := d) ha hl ?_ (fun _ hx => hx)
  intro i hi hu
  obtain ⟨hp,hm⟩ := range i hi hu
  exact ⟨hp,by omega,hm⟩

end InnerMatch

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
