module

public import ExactDiameters.Six.Scans.DirectCover
public import ExactDiameters.Six.Scans.ThinCover

/-! # Combining the two distance representations -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

open Sieve Direct

set_option maxHeartbeats 480000

variable {q cap target radius split undo : ℕ} {a data a' data' : ByteArray} {c : Chart}
    {keys ts : List ℕ} {us : List (ℕ × ℕ)}

private theorem from_two (ha : valid q c a cap = true)
    (hdist' : coversLabels a' data' = true) (ha' : valid q c a' cap = true)
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (hv : every (good (plans q radius) radius) (count q) = true)
    (hu : permutes q undo = true) (hz : every (clears (plans q radius)) (count q) = true)
    (low : ts.all (Direct.portion (plans q radius) c a keys
      (Vector.ofFn fun j => movesDown q j.val) target radius split) = true)
    (high : verify q target radius split undo keys us c data' = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts ∨ ∃ n, (t,n) ∈ us) :
    Covers 5 (q+1) target keys := by
  let ps := plans q radius
  have hp : ps = plans q radius := rfl
  rw [verify,Bool.and_eq_true] at high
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
  rcases range _ hl htop with h|⟨n,h⟩
  · exact Direct.portion_sound hz ha hp hq ht hb hmin hred hc hcol hy.1 he hel hu
      (List.all_eq_true.mp low _ h)
  have hel' := eligible_of_high ha' hb hy he (plan_cost hp (col y)).1 hs
  exact Packed.portion_sound hdist' hz ha' hp hq ht hb hmin hred hc hcol hy.1 he hel' hu
    (List.all_eq_true.mp high.2 _ h)

/-- Use the compact representation for a further list of costs, preserving
the conclusions already obtained with one byte per distance. -/
theorem with_direct (ha : valid q (chart q) (generate q (chart q) cap) cap = true)
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (low : Direct.check q cap target radius split undo keys ts = true)
    (high : Thin.check q cap target radius split undo keys us = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts ∨ ∃ n, (t,n) ∈ us) :
    Covers 5 (q+1) target keys := by
  rw [Direct.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at low
  obtain ⟨a',v',hv',hc',hi⟩ := Thin.decode_check high
  exact from_two (q := q) (cap := cap) (radius := radius) (split := split)
    (undo := undo) (c := chart q) (target := target) (keys := keys) (ts := ts) (us := us)
    ha hc' hv' hq ht low.1.1.1 low.1.1.2 low.1.2 low.2 hi range

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
