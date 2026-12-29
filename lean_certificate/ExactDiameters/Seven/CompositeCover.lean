module

public import ExactDiameters.Seven.CompositeSparse
public import ExactDiameters.Six.Residues.ResidueTail
public import ExactDiameters.Seven.StackSolve

/-! # Coverage at threshold thirty-five modulo six -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

open FoldedSix.Chinese

set_option maxHeartbeats 1500000

variable {c : Classes} {a : Stock c} {n t depth : ℕ} {y : E 5} {z : Aux} {ts : List ℕ}

theorem shade_high (hy : High 35 (decode y)) : shade y = 1 := by
  have h := congrArg ZMod.val (hy.2 (by decide))
  rw [← parity_length (by decide)] at h
  simp only [parity, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc, ZMod.val_natCast] at h
  exact h

structure Setup (z : Aux) : Prop where
  ha : FoldedSix.valid 5 z.c z.a 20 = true
  hp : z.rp = FoldedSix.plans 5 15
  hz : FoldedSix.every (FoldedSix.Direct.clears z.rp) (FoldedSix.count 5) = true
  hcuts : z.cuts = FoldedSix.Deep.cuts z.rp 15 16
  plansSeven : z.ps = plans (ops 5) 15
  extra : z.xs = options (ops 5) 15
  goodSeven : all (good (ops 5) z.ps 15) (count 5 5) = true

theorem setup_of_trained (h : trained (auxiliary 15) = true) : Setup (auxiliary 15) := by
  simp only [trained,Bool.and_eq_true] at h
  exact ⟨h.1.1,rfl,h.1.2,rfl,rfl,rfl,h.2⟩

theorem thorough_sound (ha : Certified a) (hz : Setup z) : Bound (thorough z a) := by
  intro d b h
  simp only [thorough,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact within_sound ha h
  · rw [FoldedSix.Direct.close_eq hz.hz] at h
    exact (FoldedSix.search hz.ha hz.hp).solves_sound (budget := d) (b := b) (depth := 1) h
  · exact FoldedSix.Deep.sweep_sound hz.ha hz.hcuts h

theorem accept6_sound (ha : Certified a) (hz : Setup z) (hy : High 35 (decode y))
    (h : accept6 z a y = true) : (model 5).Named [] y := by
  rw [accept6,shade_high hy,bne_self_eq_false,Bool.false_or] at h
  exact finish_sound (cap := 26) (f := within a) (k := thorough z a) ha.cap
    (fun _ _ => within_sound ha) (thorough_sound ha hz)
    hz.plansSeven hz.extra (by decide : 0 < 35) y hy.1 h

theorem costBand_sound (ha : Certified a)
    (hy : Minimal (ops 5) z.ps y) (hn : normal 5 (col y) = col y)
    (ht : (get z.ps (col y)).word.length = t) (hl : 9 ≤ t)
    {b : M} (he : mul (get z.ps (col y)).build (inv (embed b)) = y)
    (hb : 35 ≤ t + FoldedSix.len b) (h : costBand z a depth t = true) : accept6 z a y = true := by
  rw [costBand] at h
  split at h
  · rw [lowerBand] at h
    exact residual_sound he hy hn ht (both_sound ha (by omega) (by omega) h (by omega))
  · exact direct_sound hy hn ht (embed_zero b) he h

theorem composite_cover (h : check6 n depth ts = true)
    (range : ∀ t, 9 ≤ t → t ≤ 15 → t ∈ ts) : Covers 6 6 35 [] := by
  simp only [check6,verify6,Bool.and_eq_true] at h
  have ha := certified h.1 h.2.1.1
  have hz := setup_of_trained h.2.1.2
  intro g hg
  by_contra hn
  have hn' : ¬(model 5).Named [] (pack g) := by
    change ¬∃ k ∈ ([] : List ℕ), Represents (decode (pack g)) (ofKey 6 6 k)
    rwa [decode_pack]
  obtain ⟨y,hy,hny,hnorm,hmin⟩ :=
    (model 5).least_uncovered hz.goodSeven (b := pack g)
      (by change High 35 (decode (pack g)); rwa [decode_pack]) hn'
  obtain ⟨ht,b,he,hb⟩ := split hz.plansSeven hz.goodSeven y
  let t := (get (auxiliary 15).ps (col y)).word.length
  have hs : 35 ≤ t + FoldedSix.len b := hy.1.trans hb
  have hu := ha.cap b
  have hl : 9 ≤ t := by omega
  have hc := List.all_eq_true.mp h.2.2 t (range _ hl ht)
  exact hny (accept6_sound ha hz hy (costBand_sound ha hmin hnorm rfl hl he hs hc))

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
