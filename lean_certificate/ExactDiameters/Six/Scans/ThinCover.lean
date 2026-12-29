module

public import ExactDiameters.Six.Scans.ThinLabels
public import ExactDiameters.Six.Scans.PackedCover

/-! # Combining disjoint bands with independently checked distance tables -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed.Thin

set_option autoImplicit false

open Sieve Direct

set_option maxHeartbeats 480000

variable {q cap target radius split undo : ℕ} {a data a' data' : ByteArray} {c : Chart}
    {keys : List ℕ} {ts us : List (ℕ × ℕ)}

private theorem from_two (hdist : coversLabels a data = true) (ha : valid q c a cap = true)
    (hdist' : coversLabels a' data' = true) (ha' : valid q c a' cap = true)
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (low : verify q target radius split undo keys ts c data = true)
    (high : verify q target radius split undo keys us c data' = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → ∃ n, (t,n) ∈ ts ++ us) :
    Covers 5 (q+1) target keys := by
  let ps := plans q radius
  have hp : ps = plans q radius := rfl
  simp only [verify,Bool.and_eq_true] at low high
  obtain ⟨⟨⟨hv,hu⟩,hz⟩,first⟩ := low
  intro g hg
  by_contra hn
  have hn' : ¬Named keys (pack g) := by simpa only [Named, decode_pack] using hn
  obtain ⟨y,hy,hny,hcol,hmin,hred⟩ := pick hv (b := pack g) (by rwa [decode_pack]) hn'
  let p := get ps (col y)
  obtain ⟨hc,htop,hs,_⟩ := good_spec (every_spec hv _ (col_lt y))
  obtain ⟨r,hr,her⟩ := (model q).split_off_column p.build y hc
  let b := inv r
  have hb : col b = 0 := inv_zero hr
  have he : mul p.build (inv b) = y := by unfold b; rw [inv_twice]; exact her
  have hel := eligible_of_high ha hb hy he (plan_cost hp (col y)).1 hs
  have hl : target ≤ cap + p.first.length := by
    have h₁ : target ≤ estimate c a b + p.first.length := by
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hel).1
    exact h₁.trans (Nat.add_le_add_right (estimate_le ha b hb) _)
  apply hny
  obtain ⟨n,hn⟩ := range _ hl htop
  rcases List.mem_append.mp hn with h|h
  · exact portion_sound hdist hz ha hp hq ht hb hmin hred hc hcol hy.1 he hel hu
      (List.all_eq_true.mp first _ h)
  have hel' := eligible_of_high ha' hb hy he (plan_cost hp (col y)).1 hs
  exact portion_sound hdist' hz ha' hp hq ht hb hmin hred hc hcol hy.1 he hel' hu
    (List.all_eq_true.mp high.2 _ h)

theorem decode_check (h : check q cap target radius split undo keys us = true) :
    ∃ a z, valid q (chart q) a cap = true ∧ coversLabels a z = true ∧
      verify q target radius split undo keys us (chart q) z = true := by
  simp only [check] at h
  generalize generate q (chart q) = tables at h
  obtain ⟨z,f⟩ := tables
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨expand z f, compactAt f z.size z, valid_table (z := z) (flags := f) h₁, covers z f, h₂⟩

theorem combined (hq : q+1 ≤ 64) (ht : 0 < target)
    (low : Packed.check q cap target radius split undo keys ts = true)
    (high : check q cap target radius split undo keys us = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → ∃ n, (t,n) ∈ ts ++ us) :
    Covers 5 (q+1) target keys := by
  simp only [Packed.check,Bool.and_eq_true] at low
  obtain ⟨a',v',hv',hc',hi⟩ := decode_check high
  exact from_two (q := q) (cap := cap) (radius := radius) (split := split)
    (undo := undo) (c := chart q) (target := target) (keys := keys) (ts := ts) (us := us)
    (a := FoldedSix.generate q (chart q) cap)
    (data := compact (FoldedSix.generate q (chart q) cap))
    low.1.2 low.1.1 hc' hv' hq ht low.2 hi range

end UnitriangularModularDiameter.Exact.FoldedSix.Packed.Thin
