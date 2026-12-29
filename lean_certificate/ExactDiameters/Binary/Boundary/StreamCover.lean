module

public import ExactDiameters.Binary.Boundary.MatchedCover
public import ExactDiameters.Binary.Boundary.InnerCover
public import ExactDiameters.Binary.Boundary.StreamScan

/-! # Coverage from the streaming boundary tests -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Stream

set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {keys ts : List ℕ} {a : ByteArray} {p q l j r s t d k u layers m : ℕ} {f : Key → Bool}

theorem outer_sound (ha : labels a = true)
    (test : outer a keys (suite p q l j r s) t d = true) (guard : Guard11 keys t) :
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
  have hp := (Matched.odd b).trans (odd11 hb.1)
  apply Matched.no_match (p := p) (q := q) (l := l) (j := j) (r := r) (s := s) ha guard hb
  exact all_hit (wide := true) (target := true) (t := t) (d := d)
    (f := Matched.assess a keys (suite p q l j r s) t) test hx (UInt64.lt_iff_toNat_lt.mp hl) hf hu hs
    (hw b) (hw (inverse11 b)) (hw (mirror11 b)) (hw (mirror11 (inverse11 b)))
    (wall11_inv b) (wall11_reflect_inv b) (single_bit _) (single_bit _)
    (limited11 guard hb) ai am an hp (Matched.inverse_corner b)

theorem inner_sound (ha : labels a = true) (hk : 0 < k)
    (test : inner a f (suite p q l j r s) k t d layers = true) (guard : Guard10 k f t) :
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
  have hp := (InnerMatch.odd b).trans (odd10 hb.1).symm
  apply InnerMatch.no_match (p := p) (q := q) (l := l) (j := j) (r := r) (s := s) (d := d) ha hk guard hb
  exact all_hit (wide := false) (target := decide (k%2 = 1)) (t := t) (d := layers)
    (f := InnerMatch.assess a f (suite p q l j r s) k t d) test hx (UInt64.lt_iff_toNat_lt.mp hl) hf hu hs
    (hw b) (hw (inverse b)) (hw (mirror b)) (hw (mirror (inverse b)))
    (wall10_inv b) (wall10_reflect_inv b) (single_bit _) (single_bit _)
    (limited10 guard hb) ai am an hp (InnerMatch.inverse_corner b)

theorem finish_cost (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (hg : Guard10 (65-t) (act11 a keys (suite p q l j r s) t) u)
    (test : inner a (act11 a keys (suite p q l j r s) t) (suite p q l j r s)
      (65-t) u d layers = true) : Guard11 keys (t+1) :=
  h.advance (by omega) (accept := assess11 a keys (suite p q l j r s) t)
    (fun _ hx => exclude11 ha h hx) (by
      intro x hx
      obtain ⟨y,hy,hy'⟩ := no_open10 (inner_sound ha (by omega) test hg) x hx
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

end Stream

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
