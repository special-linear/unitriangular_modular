module

public import ExactDiameters.Binary.Boundary.StreamBits

/-! # All compatible pairs are reached by the streaming scan -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Stream

open Matched (Action)

set_option maxHeartbeats 450000
variable {wide target : Bool} {v a r b z w h u j s : W} {t : Nat} {f : Action}

private theorem checked {x y : Edge} {p : Bool}
    (hz : z < 2) (hw : w < 2)
    (hx : hasBit x.direct (slot y.v z) = true) (hy : hasBit y.direct (slot x.v z) = true)
    (hu : hasBit x.back (slot y.a w) = true) (hv : hasBit y.back (slot x.a w) = true)
    (hp : (p ^^ bit x.v (if wide then 8 else 7) ^^
      bit y.v (if wide then 8 else 7)) = (if wide then true else target))
    (hc : w = z ^^^ (if wide then Matched.correction x.v y.a else InnerMatch.correction x.v y.a))
    (ht : (if wide then Matched.check f h u p x y else InnerMatch.check target f h u p x y) = true) :
    f h u x.v x.a y.v y.a z w = true := by
  cases wide
  · exact InnerMatch.check_hit hz hw hx hy hu hv hp hc ht
  · exact Matched.check_hit hz hw hx hy hu hv hp hc ht

theorem run_hit
    (hv : v.toNat < count wide) (ha : a.toNat < count wide)
    (hr : r.toNat < count wide) (hb : b.toNat < count wide)
    (ea : a = applyCol u v) (eb : b = applyCol s r) (hz : z < 2) (hw : w < 2)
    (hd : limited wide t h v r z = true) (hi : limited wide t u a b w = true)
    (hm : limited wide t j r v z = true) (hn : limited wide t s b a w = true)
    (hp : (shade (embed h) ^^ bit v (if wide then 8 else 7) ^^
      bit r (if wide then 8 else 7)) = (if wide then true else target))
    (hc : w = z ^^^ (if wide then Matched.correction v b else InnerMatch.correction v b))
    (ht : run wide target (Tiles.cache wide t) f h u j s = true) :
    f h u v a r b z w = true := by
  obtain ⟨i,hi',hv₁,ha₁,hy₁,hy₂⟩ := row_mem hr hb eb hz hw hm hn
  have hx₁ := gated hv hz hd
  have hx₂ := gated ha hw hi
  simp only [run,Tiles.tile_eq,Tiles.mask_eq] at ht
  have hmem : v.toNat ∈ (Tiles.shrink wide (getPanel wide (panels wide t) h)).choices := by
    simpa [Tiles.shrink] using chosen hv hz hd
  have hpass := Array.all_eq_true_iff_forall_mem.mp ht _ hmem
  simp only [Nat.toUInt64,UInt64.ofNat_toNat,← ea,beq_iff_eq,
    nonzero_bit hx₁,nonzero_bit hx₂,Bool.or_eq_true,false_or] at hpass
  unfold combine at hpass
  have h₁ := List.all_eq_true.mp hpass _ (option_present hz hx₁)
  have h₂ := List.all_eq_true.mp h₁ _ (option_present hw hx₂)
  have h₃ := List.all_eq_true.mp h₂ _ hi'
  rw [← hv₁] at hx₁
  rw [← ha₁] at hx₂
  rw [← hv₁] at hp
  rw [← ha₁] at hc
  rw [← hv₁,← ha₁]
  exact checked (x := ⟨v,a,enabled wide (getPanel wide (panels wide t) h) (tail3 wide h) v,
    enabled wide (getPanel wide (panels wide t) u) (tail3 wide u) a⟩) (y := edge i)
    (wide := wide) (target := target) (f := f) (p := shade (embed h)) (h := h) (u := u)
    hz hw hx₁ hy₁ hx₂ hy₂ hp hc h₃

theorem all_hit {d : Nat} {x : W}
    (ht : Slices.all (scan wide target (Tiles.cache wide t) f) 0 (2 ^ dim wide) d = true)
    (hx : unpack x = h) (hl : x.toNat < 2 ^ dim wide)
    (hf : h ≤ reflectInner wide h) (hu : h ≤ inverse9 h)
    (hs : h ≤ reflectInner wide (inverse9 h))
    (hv : v.toNat < count wide) (ha : a.toNat < count wide)
    (hr : r.toNat < count wide) (hb : b.toNat < count wide)
    (ea : a = applyCol (inverse9 h) v) (eb : b = applyCol (reflectInner wide (inverse9 h)) r)
    (hz : z < 2) (hw : w < 2)
    (hd : limited wide t h v r z = true)
    (hi : limited wide t (inverse9 h) a b w = true)
    (hm : limited wide t (reflectInner wide h) r v z = true)
    (hn : limited wide t (reflectInner wide (inverse9 h)) b a w = true)
    (hp : (shade (embed h) ^^ bit v (if wide then 8 else 7) ^^
      bit r (if wide then 8 else 7)) = (if wide then true else target))
    (hc : w = z ^^^ (if wide then Matched.correction v b else InnerMatch.correction v b)) :
    f h (inverse9 h) v a r b z w = true := by
  have he := Slices.spec ht x.toNat (Nat.zero_le _) (by simpa using hl)
  simp only [scan,Nat.toUInt64,UInt64.ofNat_toNat,hx,Bool.or_eq_true,decide_eq_true_eq] at he
  have no {x y : W} (h : x ≤ y) : ¬ y < x :=
    fun e => Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h) (UInt64.lt_iff_toNat_lt.mp e)
  apply run_hit hv ha hr hb ea eb hz hw hd hi hm hn hp hc
  exact (he.resolve_left (no hf)).resolve_left
    (fun h => h.elim (no hu) (no hs))

end Stream

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
