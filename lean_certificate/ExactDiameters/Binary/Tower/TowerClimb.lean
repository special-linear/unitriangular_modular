module

public import ExactDiameters.Binary.Tower.MaskExhaust
public import ExactDiameters.Binary.Tower.BorderBits10
public import ExactDiameters.Binary.Tower.TowerBridge
public import ExactDiameters.Binary.Tower.BorderBits11
public import BinaryClimb

/-! # Coverage by boundary vectors in size 10 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {t d : ℕ} {k : ℕ} {f : Key → Bool} {g : Key}

theorem limited10 (guard : Guard10 k f t) (h : Open10 k f g) :
    limited false t (inner10 g) (wall10 g) (wall10 (mirror g)) (g.v &&& 1) = true := by
  apply List.all_eq_true.mpr
  intro i _
  let j := (offset false i.val.toUInt64).toNat
  have hj : j < 512 := UInt64.lt_iff_toNat_lt.mp (offset10_lt _)
  have he : j.toUInt64 = offset false i.val.toUInt64 := UInt64.ofNat_toNat
  have hl := guard.shift h j hj
  rw [← entry_cost10 (offset false i.val.toUInt64) hj rfl, he] at hl
  rw [decide_eq_true_eq,tail10_formula]
  exact hl

theorem rebuild10 (g : Key) :
    decode (frame10 (inner10 g) (wall10 g) (wall10 (mirror g)) (g.v &&& 1)) = decode g := by
  rw [frame10_bits]
  apply key_congr
  simp [same,UInt64.and_assoc]

theorem close10 {p : Key → Bool} (guard : Guard10 k f t)
    (fail : ∀ b, Open10 k f b → p b ≠ true)
    (test : exhaust false t d (fun h v r z => p (frame10 h v r z)) = true) :
    ∀ g, ¬Open10 k f g := by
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
  apply fail _ (open10_congr (rebuild10 b).symm hb)
  exact exhaust_hit test hx (UInt64.lt_iff_toNat_lt.mp hl) hf hu hs
    (hw b) (hw (inverse b)) (hw (mirror b)) (hw (mirror (inverse b)))
    (wall10_inv b) (wall10_reflect_inv b) (single_bit _) (single_bit _)
    (limited10 guard hb) ai am an

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Coverage by boundary vectors in size 11 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem wall11_reflect_inv (g : Wide) :
    wall11 (mirror11 (inverse11 g)) =
      applyCol (reflectInner true (inverse9 (inner11 g))) (wall11 (mirror11 g)) := by
  have he : value11 (mirror11 (inverse11 g)) = value11 (inverse11 (mirror11 g)) := by
    apply matrix_injective
    rw [value11_mirror,value11_inverse,value11_inverse,reflected_inverse (value11_mirror g)]
  obtain ⟨hi,hw⟩ := sides11_agree (mirror11 (inverse11 g)) (inverse11 (mirror11 g)) (by
    intro i j h
    apply val_inj
    rw [← upper_entry _ h,← upper_entry _ h,he])
  rw [inner11_reflect,inner11_inv,inner11_inv] at hi
  rw [hw,wall11_inv,hi]

variable {t d : ℕ} {keys : List ℕ} {g : Wide}

theorem limited11 (guard : Guard11 keys t) (h : Missing keys g) :
    limited true t (inner11 g) (wall11 g) (wall11 (mirror11 g)) (g.w &&& 1) = true := by
  apply List.all_eq_true.mpr
  intro i _
  let j := (offset true i.val.toUInt64).toNat
  have hj : j < 1024 := UInt64.lt_iff_toNat_lt.mp (offset11_lt _)
  have he : j.toUInt64 = offset true i.val.toUInt64 := UInt64.ofNat_toNat
  have hl := guard.shift h j hj
  rw [← entry_cost11 (offset true i.val.toUInt64) hj rfl, he] at hl
  rw [decide_eq_true_eq,tail11_formula]
  exact hl

theorem rebuild11 (g : Wide) :
    value11 (frame11 (inner11 g) (wall11 g) (wall11 (mirror11 g)) (g.w &&& 1)) = value11 g := by
  rw [frame11_bits]
  have he : decode ⟨g.x &&& triangle,g.v &&& 511⟩ = decode (front g) := by
    apply key_congr
    simp [same,front,UInt64.and_assoc]
  exact (above_congr he _).trans (trim_end (front g) g.w)

theorem close11 {p : Wide → Bool} (guard : Guard11 keys t)
    (fail : ∀ b, Missing keys b → p b ≠ true)
    (test : exhaust true t d (fun h v r z => p (frame11 h v r z)) = true) :
    ∀ g, ¬Missing keys g := by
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
  apply fail _ (missing_congr (rebuild11 b).symm hb)
  exact exhaust_hit test hx (UInt64.lt_iff_toNat_lt.mp hl) hf hu hs
    (hw b) (hw (inverse11 b)) (hw (mirror11 b)) (hw (mirror11 (inverse11 b)))
    (wall11_inv b) (wall11_reflect_inv b) (single_bit _) (single_bit _)
    (limited11 guard hb) ai am an

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## The terminal sweeps exclude all remaining counterexamples -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

variable {a : ByteArray} {keys : List ℕ} {f : Key → Bool}
    {k t depth limit layers : ℕ}

theorem odd10 {g : Key} (h : High k (decode g)) :
    decide (k % 2 = 1) = shade g := by
  have he := (shade_len g).trans (h.2 (dvd_refl 2))
  have key : ∀ (u : ZMod 2) (b : Bool), val b = u → decide (u.val = 1) = b := by decide
  simpa only [ZMod.val_natCast] using key _ _ he

theorem odd11 {g : Wide} (h : High 65 (value11 g)) : parity11 g = true := by
  have he := (parity_length11 g).trans (h.2 (dvd_refl 2))
  have key : ∀ b : Bool, val b = (65 : ZMod 2) → b = true := by decide
  exact key _ he

theorem end10_sound (ha : labels a = true) (hk : 0 < k)
    (test : end10 a f k t depth limit layers = true) (guard : Guard10 k f t) :
    ∀ x, ¬Open10 k f x := by
  apply close10 (p := judge10 a f k t depth (first10 limit)) guard _ test
  intro b hb
  simp only [judge10,odd10 hb.1,bne_self_eq_false,Bool.false_or]
  exact reject10 ha guard hk hb

theorem end11_sound (ha : labels a = true)
    (test : end11 a keys t limit layers = true) (guard : Guard11 keys t) :
    Covers 10 2 65 keys := by
  apply top_cover
  apply close11 (p := judge11 a keys t (first11 limit)) guard _ test
  intro g hg
  rw [judge11,odd11 hg.1,Bool.not_true,Bool.false_or]
  exact reject11 ha guard hg

theorem raise11 {s l : ℕ} (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (hg : Guard10 (65-t) (next11 a keys l t) s)
    (test : end10 a (next11 a keys l t) (65-t) s depth limit layers = true) :
    Guard11 keys (t+1) :=
  raise_outer ha h (by omega) hg (fun b g => end10_sound ha (by omega) test g b)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end
