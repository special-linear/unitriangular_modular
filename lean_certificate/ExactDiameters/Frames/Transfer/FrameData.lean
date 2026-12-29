module

public import FrameDrive
public import ExactDiameters.Frames.Transfer.FrameCarry

/-! # Checking the word estimates in two consecutive dimensions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {v : Arithmetic E} {d : Data k q E F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {base first undo threshold layers a e : ℕ} {times ts : List ℕ}

structure Correct (d : Data k q E F) (base first radius undo : ℕ) : Prop where
  valid : Frames.valid o d.chart d.labels base = true
  small : d.small = plans o first
  smallGood : all (good o d.small first) (count k q) = true
  perm : permutes k q undo = true
  large : d.outer = plans z radius
  largeGood : all (good z d.outer radius) (count (k+1) q) = true
  stable : Cluster.stable z d.outer = true
  color : ∀ i < count (k+1) q, (q+1)%2 = 1 ∨
    z.shade (get d.outer i).build = (get d.outer i).word.length % 2
  inner : Realized M d.inner
  short : Realized M d.short
  paths : Realized N d.paths
  pair : Realized N d.pair

theorem correct [BEq E] [BEq F]
    (hd : valid o (chart o) (generate o (chart o) base) base = true)
    (h : ready o z first radius undo = true) :
    Correct M N (prepare o z base first radius a e) base first radius undo := by
  simp only [ready,Bool.and_eq_true] at h
  have sm := choices_realized M h.1.1.1.1 a
  have lg := choices_realized N h.1.1.2 e
  refine ⟨hd,rfl,h.1.1.1.1,h.1.1.1.2,rfl,h.1.1.2,h.1.2,?_,sm,trim_realized M sm 3,
    lg,trim_realized N lg 2⟩
  intro i hi
  simpa only [prepare,Bool.or_eq_true,beq_iff_eq] using all_spec h.2 i hi

theorem fast_cost (h : Correct M N d base first radius undo) (hv : Agrees o v) :
    Bound M (quickBound o v d) :=
  fun _ _ he => quick_sound M h.valid hv h.short he

theorem strong_cost (h : Correct M N d base first radius undo) (hv : Agrees o v) :
    Bound M (strongBound o v d) :=
  close_bound M h.valid hv h.inner 1

def Accurate {l : ℕ} {Y : Type} {z : Ops l q Y} (N : Model z) :=
  (q+1)%2 = 0 → ∀ g, z.shade g = N.len g % 2

theorem conclude_sound [BEq F] [LawfulBEq F]
    (h : Correct M N d base first radius undo) (hr : Fits M N r)
    (hv : Agrees o v) (hu : Agrees z u) (hc : Ceiling M cap)
    (hz : Accurate N) (ht : 0 < target) :
    Recognizes N target keys (conclude o z v u r d cap target keys) := by
  intro g hg he
  have hl : target ≤ N.len g := hg.1
  have fail (hh : N.len g ≤ target-1) : N.Named keys g := by omega
  have F₁ := fast_cost M N h hv
  have F₂ := strong_cost M N h hv
  simp only [conclude,Bool.or_eq_true] at he
  rcases he with ((((((((((((h₀|he)|he)|he)|he)|he)|he)|he)|he)|he)|he)|he)|he)|he
  · rw [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h₀
    apply (h₀.2 _).elim
    rw [hz h₀.1]
    have := congrArg ZMod.val (hg.2 (Nat.dvd_of_mod_eq_zero h₀.1))
    simpa only [Model.len,ZMod.val_natCast] using this
  · exact fail (ends_sound M N hr hu h.pair hc F₁ he)
  · exact fail (ends_sound M N hr hu h.paths hc F₁ he)
  · exact fail (hunt_sound M N hr hu h.pair hc F₁ he)
  · exact fail (ends_sound M N hr hu h.paths hc F₂ he)
  · exact fail (hunt_sound M N hr hu h.paths hc F₁ he)
  · exact fail (hunt_sound M N hr hu h.pair hc F₁ he)
  · exact N.exceptional_named he
  · exact fail (hunt_sound M N hr hu h.paths hc F₁ he)
  · exact fail (hunt_sound M N hr hu h.paths hc F₂ he)
  · exact fail (hunt_sound M N hr hu h.pair hc F₁ he)
  · exact fail (hunt_sound M N hr hu h.paths hc F₁ he)
  · exact fail (hunt_sound M N hr hu h.paths hc F₂ he)
  · exact fail (hunt_sound M N hr hu h.paths hc F₂ he)

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
