module

public import ExactDiameters.Seven.StackLink
public import ExactDiameters.Seven.StackCorner

/-! # Coverage at threshold thirty-five modulo seven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

theorem cover_of_lifts (z : Tables 6) (hz : Correct z) (hc : Ceiling 6 25)
    (h10 : Lifted z 10) (h11 : Lifted z 11) (h12 : Lifted z 12)
    {d : ℕ} (h13 : lastBand z d = true) : Covers 6 7 35 keys7 := by
  intro g hg
  by_contra hn
  have hn' : ¬(model 6).Named keys7 (pack g) := by
    change ¬∃ k ∈ keys7, Represents (decode (pack g)) (ofKey 6 7 k)
    rwa [decode_pack]
  obtain ⟨y,hy,hny,hnorm,hmin⟩ :=
    (model 6).least_uncovered hz.goodSeven (b := pack g)
      (by change High 35 (decode (pack g)); rwa [decode_pack]) hn'
  have hl : 35 ≤ cost y := hy.1
  obtain ⟨ht,b,he,hb⟩ := split hz.plansSeven hz.goodSeven y
  let t := (get z.ps (col y)).word.length
  have hs : 35 ≤ t + FoldedSix.len b := hl.trans hb
  have hu := hc b
  have ht' : t ≤ 13 := ht
  have hf := recognize_sound hz hc
  by_cases heq : t = 13
  · have hh := hz.labels
    rw [FoldedSix.valid,Bool.and_eq_true] at hh
    exact hny (lastBand_sound hh.1 hf h13 (y := y) hnorm heq hmin hl)
  have heq' : Lifted z t := by
    rcases (by omega : t = 10 ∨ t = 11 ∨ t = 12) with h|h|h
    · rwa [h]
    · rwa [h]
    · rwa [h]
  exact hny (hf y hl (residual_sound he hmin hnorm rfl (heq' b (by omega))))

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
