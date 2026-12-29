module

public import ExactDiameters.Binary.Boundary.MatchedBits
public import ExactDiameters.Binary.Boundary.TileScan

/-! # Completeness of the two corner tests -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Matched
set_option maxHeartbeats 1500000

theorem check_hit {f : Action} {h u z w : W} {p : Bool} {x y : Edge}
    (hz : z < 2) (hw : w < 2)
    (hx : hasBit x.direct (slot y.v z) = true) (hy : hasBit y.direct (slot x.v z) = true)
    (hu : hasBit x.back (slot y.a w) = true) (hv : hasBit y.back (slot x.a w) = true)
    (hpar : parity p x y = true) (hc : w = z ^^^ correction x.v y.a)
    (ht : check f h u p x y = true) :
    f h u x.v x.a y.v y.a z w = true := by
  obtain ⟨hl,he,_⟩ := agreement _ _ _ _ _ hz hx hy
  have hr := (agreement _ _ _ _ _ hw hu hv).1
  have hd := choose hz hx hy
  have hb := choose hw hu hv
  subst w
  simp only [check,hpar,Bool.not_true,Bool.false_or,compatible,backMask,Bool.or_eq_true,
    beq_iff_eq,Bool.and_eq_true] at ht
  have ha := ht.resolve_left (fun h => h.elim hr hl)
  rcases he with rfl|rfl
  · exact ha.1.resolve_left (fun h => h.elim hd hb)
  exact ha.2.resolve_left (fun h => h.elim hd hb)

theorem meet_hit {t : Nat} {f : Action} {h u j s v a r b z w : W}
    (hv : v.toNat < count true) (ha : a.toNat < count true)
    (hr : r.toNat < count true) (hb : b.toNat < count true)
    (ea : a = applyCol u v) (eb : b = applyCol s r) (hz : z < 2) (hw : w < 2)
    (hd : limited true t h v r z = true) (hi : limited true t u a b w = true)
    (hm : limited true t j r v z = true) (hn : limited true t s b a w = true)
    (hp : (shade (embed h) ^^ bit v 8 ^^ bit r 8) = true) (hc : w = z ^^^ correction v b)
    (ht : meet f h u (collect true (panels true t) h u) (collect true (panels true t) j s)
      = true) : f h u v a r b z w = true := by
  obtain ⟨x,hx,ex,ax,hx₁,hx₂⟩ := collected hv ha ea hz hw hd hi
  obtain ⟨y,hy,ey,ay,hy₁,hy₂⟩ := collected hr hb eb hz hw hm hn
  rw [← ey] at hx₁
  rw [← ay] at hx₂
  rw [← ex] at hy₁
  rw [← ax] at hy₂
  have h₁ := List.all_eq_true.mp ht _ hx
  have h₂ := List.all_eq_true.mp h₁ _ (option_present hz hx₁)
  have h₃ := List.all_eq_true.mp h₂ _ (option_present hw hx₂)
  rw [← ex,← ey] at hp
  rw [← ex,← ay] at hc
  rw [← ex,← ax,← ey,← ay]
  exact check_hit hz hw hx₁ hy₁ hx₂ hy₂ hp hc (List.all_eq_true.mp h₃ _ (table_mem hy))

theorem all_hit {t d : Nat} {f : Action} {h v a r b z w x : W}
    (ht : Slices.all (scan (Tiles.cache true t) f) 0 (2 ^ dim true) d = true)
    (hx : unpack x = h) (hl : x.toNat < 2 ^ dim true)
    (hf : h ≤ reflectInner true h) (hu : h ≤ inverse9 h)
    (hs : h ≤ reflectInner true (inverse9 h))
    (hv : v.toNat < count true) (ha : a.toNat < count true)
    (hr : r.toNat < count true) (hb : b.toNat < count true)
    (ea : a = applyCol (inverse9 h) v) (eb : b = applyCol (reflectInner true (inverse9 h)) r)
    (hz : z < 2) (hw : w < 2)
    (hd : limited true t h v r z = true)
    (hi : limited true t (inverse9 h) a b w = true)
    (hm : limited true t (reflectInner true h) r v z = true)
    (hn : limited true t (reflectInner true (inverse9 h)) b a w = true)
    (hp : (shade (embed h) ^^ bit v 8 ^^ bit r 8) = true) (hc : w = z ^^^ correction v b) :
    f h (inverse9 h) v a r b z w = true := by
  have he := Slices.spec ht x.toNat (Nat.zero_le _) (by simpa using hl)
  simp only [scan,Nat.toUInt64,UInt64.ofNat_toNat,hx,Bool.or_eq_true,decide_eq_true_eq,
    Tiles.select_eq] at he
  have no {x y : W} (h : x ≤ y) : ¬ y < x :=
    fun e => Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h) (UInt64.lt_iff_toNat_lt.mp e)
  apply meet_hit hv ha hr hb ea eb hz hw hd hi hm hn hp hc
  exact (he.resolve_left (no hf)).resolve_left
    (fun h => h.elim (no hu) (no hs))

end Matched

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
