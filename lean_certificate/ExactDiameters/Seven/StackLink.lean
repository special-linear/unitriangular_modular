module

public import ExactDiameters.Seven.StackSolve
public import SevenStack
public import ExactDiameters.Six.Residues.RelaySound

/-! # Passing the high six-row residuals to the seven-row tests -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

variable {z : Tables 6} {t d : ℕ} {ts : List ℕ}

structure Correct (z : Tables 6) : Prop where
  labels : FoldedSix.valid 6 z.c z.a 19 = true
  plansSix : z.rp = FoldedSix.plans 6 11
  goodSix : FoldedSix.every (FoldedSix.good z.rp 11) (FoldedSix.count 6) = true
  columnsSix : FoldedSix.every (FoldedSix.Direct.clears z.rp) (FoldedSix.count 6) = true
  permute : FoldedSix.Sieve.permutes 6 115222 = true
  deep : z.alternatives = FoldedSix.Deep.cuts z.rp 11 16
  plansSeven : z.ps = plans (ops 6) 13
  extra : z.xs = options (ops 6) 13
  goodSeven : all (good (ops 6) z.ps 13) (count 5 6) = true

theorem correct_of_ready (h : ready (tables 6) = true) : Correct (tables 6) := by
  simp only [ready,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1,rfl,h.1.1.1.2,h.1.1.2,h.1.2,rfl,rfl,rfl,h.2⟩

theorem recognize_sound (hz : Correct z) (hc : Ceiling 6 25) :
    Recognizes 35 keys7 (recognize z) := by
  refine finish_sound hc ?_ ?_ hz.plansSeven hz.extra (by decide)
  · intro d b h
    rw [quick,FoldedSix.Direct.quick_eq hz.columnsSix] at h
    exact (FoldedSix.search hz.labels hz.plansSix).solves_sound (budget := d) (b := b) (depth := 0)
      h
  · intro d b h
    rw [strong,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [FoldedSix.Direct.close_eq hz.columnsSix] at h
      exact (FoldedSix.search hz.labels hz.plansSix).solves_sound (budget := d) (b := b) (depth := 1) h
    · exact FoldedSix.Deep.sweep_sound hz.labels hz.deep h

def Lifted (z : Tables 6) (t : ℕ) :=
  ∀ b : FoldedSix.E 6, 35-t ≤ FoldedSix.len b →
    residual z.ps (directory z.ps t) (recognize z) b = true

theorem liftBand_sound (hz : Correct z) (ht : t < 35) (h : liftBand z t d ts = true)
    (range : ∀ i, 35-t ≤ 19+i → i ≤ 11 → i ∈ ts) : Lifted z t := by
  intro b hb
  refine FoldedSix.Relay.upper_tail hz.labels hz.plansSix (by decide) (by omega)
    hz.goodSix hz.permute hz.columnsSix (split := d) (target := 35-t)
    (f := advance z t (directory z.ps t)) h range ?_ b ⟨hb,fun he => False.elim
      ((by decide : ¬2 ∣ 6+1) he)⟩
  intro u hu hh
  rw [advance,Bool.or_eq_true] at hh
  rcases hh with hh|hh
  · have := FoldedSix.Deep.sweep_sound hz.labels hz.deep hh
    omega
  · exact hh

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
