module

public import ExactDiameters.Six.Residues.ResidueStep
public import SixTails

/-! # Upper bounds read from the retained masks -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Chinese

set_option autoImplicit false

variable {c : Classes} {a : Stock c} {k d i : ℕ} {b : B}

structure Certified (a : Stock c) : Prop where
  chart : complete c = true
  top : closed (layer c (edges c) 25) = true
  masks : ∀ k, 20 ≤ k → k ≤ 24 → missing a k = holes (layer c (edges c) k)

theorem certified (hc : complete c = true) (h : (stock c).done = true) :
    Certified (stock c) := by
  refine ⟨hc,h,?_⟩
  intro k hl hu
  rcases (by omega : k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Certified.cap (ha : Certified a) (g : M) : len g ≤ 26 :=
  ceiling ha.chart (layer_sound ha.chart 25) ha.top g

theorem Certified.top_bound (ha : Certified a) (g : M) (hp : parity (binary g) = 1) :
    len g ≤ 25 := by
  have he := closed_bound ha.chart (layer_sound ha.chart 25) ha.top (ternary g) (binary g) hp
  rwa [pair_projections] at he

theorem Certified.reached (ha : Certified a) (hl : 20 ≤ k) (hu : k ≤ 24)
    (hi : i < c.reps.size) (h : (atN (missing a k) i).testBit (indexB b) = false) :
    (atN (layer c (edges c) k) i).testBit (indexB b) = true := by
  rw [ha.masks _ hl hu,holes,atN_ofFn _ hi,Nat.testBit_xor,full_bit (index_lt _)] at h
  simpa [atN,getElem!_pos,hi] using h

theorem within_sound (ha : Certified a) {g : M} (h : within a d g = true) : len g ≤ d := by
  let k := d - ((d+parity (binary g))%2)
  have he : k ≤ d := Nat.sub_le _ _
  have hb := parity_lt (binary g)
  have hp (hl : 20 ≤ k) : parity (binary g) = k%2 := by unfold k at *; omega
  simp only [within,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  rcases h with hu|⟨hl,hh⟩
  · change 25 ≤ k at hu
    by_cases ht : k = 25
    · have h' := hp (by omega)
      rw [ht] at h'
      exact (ha.top_bound g h').trans (by omega)
    exact (ha.cap g).trans (by omega)
  · change 20 ≤ k at hl
    by_cases hu : 25 ≤ k
    · by_cases ht : k = 25
      · have h' := hp hl
        rw [ht] at h'
        exact (ha.top_bound g h').trans (by omega)
      exact (ha.cap g).trans (by omega)
    have h' := ha.reached hl (by omega) (signed_slot ha.chart (ternary g)).1 hh
    have := (layer_sound ha.chart k).bound ha.chart (hp hl) h'
    rw [pair_projections] at this
    exact this.trans he

end UnitriangularModularDiameter.Exact.FoldedSix.Chinese
