module

public import ExactDiameters.Joint.JointPairs
public import ExactDiameters.Joint.JointMinimal
public import ExactDiameters.Frames.Reduction.FrameCenterProof

/-! # Exhaustion by short columns and pairs of boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {k q t cap target n i j : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic E} {r : Coordinates E F}
    {w : Center.Interior E F} {b : E} {y : F} {h : Search}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z) {c : Chart} {a : ByteArray}
    {radius base depth : ℕ} {l : Link E F}

theorem cover [BEq E] [BEq F] [LawfulBEq F]
    (hw : Center.Lawful M N w) (hr : Laws o z w r) (hu : Agrees o u)
    (hd : valid o c a base = true) (hf : Recognizes N target keys accept)
    (hl : Fits M N l) (hp : ps = plans z radius)
    (hv : all (good z ps radius) (count (k+1) q) = true) (hm : Ceiling M cap)
    (small : ∀ j, target ≤ j+cap → j ≤ radius → j < t → Handled z N ps target keys j)
    (run : check o z w u r c a target accept ps h t n depth = true) :
    Covers (k+2) (q+1) target keys := by
  classical
  intro g hg
  by_contra hn
  have h0 : Miss N target keys (N.pack g) := by
    refine ⟨by rwa [N.restore],?_⟩
    change ¬∃ j ∈ keys, Represents (N.decode (N.pack g)) (ofKey (k+2) (q+1) j)
    rwa [N.restore]
  let score (b : F) := order o c (w.core b)
  have ex : ∃ i, ∃ b, Miss N target keys b ∧ score b = i := ⟨_,_,h0,rfl⟩
  obtain ⟨x,hx,hx'⟩ := Nat.find_spec ex
  obtain ⟨i,hi',hi,j,hj,s,hs,hb⟩ :=
    Center.signed_slot M (Bool.and_eq_true_iff.mp hd).1 (w.core x) (hw.core x)
  have hs' : 2*s < signs (k+1) := by
    unfold signs at hs ⊢
    rw [pow_succ]
    omega
  obtain ⟨s₁,h₁,hb₁,hv₁⟩ := hr.balance (z.flip (2*s) x)
  obtain ⟨s₂,h₂,hb₂,hv₂,ha⟩ := hr.positive (z.flip s₁ (z.flip (2*s) x))
  let y := z.flip s₂ (z.flip s₁ (z.flip (2*s) x))
  have hy : Miss N target keys y := miss_flip N (miss_flip N (miss_flip N hx hs') h₁) h₂
  have hcore : w.core y = o.join c.reps[i]! c.rows[j]! := by
    unfold y; rw [hb₂,hb₁,hr.signed s hs,hb]
  have hpos : prefer o r (point z y).v = true := by unfold y; rwa [hv₂]
  have best (p : F) (h : Miss N target keys p) : i ≤ score p := by
    rw [show i = Nat.find ex from hi'.trans hx']
    exact Nat.find_min' ex ⟨p,h,rfl⟩
  have h₁ := best _ (miss_reflect N hy)
  have h₂ := best _ (miss_inv N hy)
  have h₃ := best _ (miss_reflect N (miss_inv N hy))
  simp only [score,hr.reflect,hr.inverse] at h₁ h₂ h₃
  have low := column_threshold M N hl hp hv hm small
  have hfour : Four z ps t y :=
    ⟨low _ hy,low _ (miss_reflect N (miss_inv N hy)),low _ (miss_inv N hy),
      low _ (miss_reflect N hy)⟩
  rw [check] at run
  have hsweep := Slices.spec run _ (Nat.zero_le i) (by simpa using hi)
  rw [slice] at hsweep
  have hh := all_spec hsweep _ hj
  rw [← hcore] at hh
  simp only [examine,not_lt.mpr h₁,not_lt.mpr h₂,not_lt.mpr h₃,
    decide_false,Bool.false_or] at hh
  exact hy.2 (pairs_sound M N hw hr hu hd hf hy.1 hfour hpos ha hh)

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
