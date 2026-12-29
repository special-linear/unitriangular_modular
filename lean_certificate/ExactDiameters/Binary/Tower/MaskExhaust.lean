module

public import ExactDiameters.Binary.Tower.MaskRows

/-! # Every admissible pair occurs in the sweep over middle squares -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000

theorem exhaust_hit {large : Bool} {t d : Nat} {f : W → W → W → W → Bool}
    {h v a r b z w x : W}
    (ht : exhaust large t d f = true)
    (hx : unpack x = h) (hl : x.toNat < 2 ^ dim large)
    (hf : h ≤ reflectInner large h) (hu : h ≤ inverse9 h)
    (hs : h ≤ reflectInner large (inverse9 h))
    (hv : v.toNat < count large) (ha : a.toNat < count large)
    (hr : r.toNat < count large) (hb : b.toNat < count large)
    (ea : a = applyCol (inverse9 h) v) (eb : b = applyCol (reflectInner large (inverse9 h)) r)
    (hz : z < 2) (hw : w < 2)
    (hd : limited large t h v r z = true)
    (hi : limited large t (inverse9 h) a b w = true)
    (hm : limited large t (reflectInner large h) r v z = true)
    (hn : limited large t (reflectInner large (inverse9 h)) b a w = true) :
    f h v r z = true := by
  have he := Slices.spec ht x.toNat (Nat.zero_le _) (by simpa using hl)
  simp only [borders,Nat.toUInt64,UInt64.ofNat_toNat,hx,Bool.or_eq_true,
    decide_eq_true_eq] at he
  have no {x y : W} (h : x ≤ y) : ¬ y < x :=
    fun e => Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h) (UInt64.lt_iff_toNat_lt.mp e)
  apply crossed hv ha hr hb ea eb hz hw hd hi hm hn
  exact (he.resolve_left (no hf)).resolve_left
    (fun h => h.elim (no hu) (no hs))

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
