module

public import ExactDiameters.Binary.Boundary.InnerMask
public import ExactDiameters.Binary.Boundary.MatchedHits

/-! # The matched scan covers the required residuals -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace InnerMatch

open Matched (Action backMask choose)

variable {target : Bool}

set_option maxHeartbeats 1500000

theorem check_hit {f : Action} {h u z w : W} {p : Bool} {x y : Edge}
    (hz : z < 2) (hw : w < 2)
    (hx : hasBit x.direct (slot y.v z) = true) (hy : hasBit y.direct (slot x.v z) = true)
    (hu : hasBit x.back (slot y.a w) = true) (hv : hasBit y.back (slot x.a w) = true)
    (hpar : parity p x y = target) (hc : w = z ^^^ correction x.v y.a)
    (ht : check target f h u p x y = true) :
    f h u x.v x.a y.v y.a z w = true := by
  obtain ⟨hl,he,_⟩ := agreement _ _ _ _ _ hz hx hy
  have hr := (agreement _ _ _ _ _ hw hu hv).1
  have hd := choose hz hx hy
  have hb := choose hw hu hv
  subst w
  simp only [check,hpar,bne_self_eq_false,Bool.false_or,compatible,backMask,Bool.or_eq_true,
    beq_iff_eq,Bool.and_eq_true] at ht
  have ha := ht.resolve_left (fun h => h.elim hr hl)
  rcases he with rfl|rfl
  · exact ha.1.resolve_left (fun h => h.elim hd hb)
  exact ha.2.resolve_left (fun h => h.elim hd hb)

theorem meet_hit {t : Nat} {f : Action} {h u j s v a r b z w : W}
    (hv : v.toNat < count false) (ha : a.toNat < count false)
    (hr : r.toNat < count false) (hb : b.toNat < count false)
    (ea : a = applyCol u v) (eb : b = applyCol s r) (hz : z < 2) (hw : w < 2)
    (hd : limited false t h v r z = true) (hi : limited false t u a b w = true)
    (hm : limited false t j r v z = true) (hn : limited false t s b a w = true)
    (hp : (shade (embed h) ^^ bit v 7 ^^ bit r 7) = target) (hc : w = z ^^^ correction v b)
    (ht : meet target f h u (collect false (panels false t) h u) (collect false (panels false t) j s)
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
    (ht : Slices.all (scan target (Tiles.cache false t) f) 0 (2 ^ dim false) d = true)
    (hx : unpack x = h) (hl : x.toNat < 2 ^ dim false)
    (hf : h ≤ reflectInner false h) (hu : h ≤ inverse9 h)
    (hs : h ≤ reflectInner false (inverse9 h))
    (hv : v.toNat < count false) (ha : a.toNat < count false)
    (hr : r.toNat < count false) (hb : b.toNat < count false)
    (ea : a = applyCol (inverse9 h) v) (eb : b = applyCol (reflectInner false (inverse9 h)) r)
    (hz : z < 2) (hw : w < 2)
    (hd : limited false t h v r z = true)
    (hi : limited false t (inverse9 h) a b w = true)
    (hm : limited false t (reflectInner false h) r v z = true)
    (hn : limited false t (reflectInner false (inverse9 h)) b a w = true)
    (hp : (shade (embed h) ^^ bit v 7 ^^ bit r 7) = target) (hc : w = z ^^^ correction v b) :
    f h (inverse9 h) v a r b z w = true := by
  have he := Slices.spec ht x.toNat (Nat.zero_le _) (by simpa using hl)
  simp only [scan,Nat.toUInt64,UInt64.ofNat_toNat,hx,Bool.or_eq_true,decide_eq_true_eq,
    Tiles.select_eq] at he
  have no {x y : W} (h : x ≤ y) : ¬ y < x :=
    fun e => Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h) (UInt64.lt_iff_toNat_lt.mp e)
  apply meet_hit hv ha hr hb ea eb hz hw hd hi hm hn hp hc
  exact (he.resolve_left (no hf)).resolve_left
    (fun h => h.elim (no hu) (no hs))

end InnerMatch

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
