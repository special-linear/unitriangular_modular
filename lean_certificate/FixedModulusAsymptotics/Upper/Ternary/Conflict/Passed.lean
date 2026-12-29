module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Waiting
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Conflict

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three Pending

variable {f : Read} {B : Columns} {i j n n' : ℕ} {l l' : List Col}
  {s t : Sum} {c c' : ℚ} {q : Q} {p : Last ℕ} {z : Col}


theorem carry_blank (h : Valid q j) (hz : f z = 0) (hs : ready f s)
    (ht : Seen f B (j+1) q s) :
    ∃ v, v ≠ 0 ∧ s.Y j+v ≠ 0 ∧
      ready f (step B j z s v) ∧ Seen f B j q (step B j z s v) := by
  obtain ⟨v,hv,hx,he⟩ := blank B h (f s.H) s.Y ht
  have hh : f (step B j z s v).H = f s.H := by rw [phase,hz,mul_zero,add_zero]
  exact ⟨v,hv,hx,by rwa [ready,hh],by rw [Seen,hh]; simpa [update,step] using he⟩

theorem Valid.after (h : Valid q j) (hj : j < i) : Valid q i ∧ Far i q := by
  constructor
  · intro p hp
    exact ⟨(h p hp).1.trans hj,(h p hp).2⟩
  intro p hp
  have ht := (h p hp).1
  omega

theorem distant (h : Valid q (i+l.length)) (hf : Far (i+l.length) q)
    (hc : Closed f B i l n c)
    (ht : ∀ s, ready f s → Seen f B (i+l.length) q s → Done f B i l n (c-(1-beta)) s) :
    Prefix f B i l n c q := by
  constructor
  · exact h
  · rw [end_far hf]; exact hc.flex
  · rw [end_far hf]; exact fun _ => hc
  · rwa [end_far hf]
  · intro p hp hj; exact (hf p hp hj).elim
  · intro s hs he
    obtain ⟨v,hv,hx,hr,hu⟩ := carry_blank h (map_zero f) hs he
    exact (ht _ hr hu).zero rfl hs hv hx
  exact hc.nothing.gap

theorem Prefix.blank (h : Prefix f B i l n c q) : Prefix f B i (l++[0]) n c q := by
  have he : i+(l++[0]).length = i+l.length+1 := by simp [add_assoc]
  obtain ⟨hv,hf⟩ := h.valid.after (show i+l.length < i+(l++[0]).length by omega)
  exact distant hv hf h.gap (by rw [he]; exact h.scoredGap)

theorem Prefix.invisible (h : Prefix f B i l n c q) (hz : f z = 0) :
    Prefix f B i (l++[z]) (n+1) (endCost B (i+l.length) q c) q := by
  have he : i+(l++[z]).length = i+l.length+1 := by simp [add_assoc]
  obtain ⟨hv,hf⟩ := h.valid.after (show i+l.length < i+(l++[z]).length by omega)
  apply distant hv hf
  · intro s hs
    obtain ⟨v,hu,hx⟩ := clean (s.Y (i+l.length))
    have hr : ready f (step B (i+l.length) z s v) := by
      rwa [ready,phase,hz,mul_zero,add_zero]
    simpa [paid,hx] using h.plan.1 hr (slot f B _ z s v hu hs)
  rw [he]
  intro s hs ht
  obtain ⟨v,hu,hx,hr,hg⟩ := carry_blank h.valid hz hs ht
  simpa [paid,hx] using (h.test _ hr hg).thenPack (slot f B _ z s v hu hs)

theorem Prefix.forget (h : Prefix f B i l n c (some p)) :
    Prefix f B i l n c (some ⟨p.loc,p.r,p.nz,[]⟩) := by
  have ht := (h.valid p rfl).1
  have he (j : ℕ) (s : Sum) (he : Seen f B j (some ⟨p.loc,p.r,p.nz,[]⟩) s) :
      Seen f B j (some p) s := by
    simp [Seen,Conflict.test] at he
    exact ⟨p,rfl,.inl he⟩
  constructor
  · intro u hu; cases hu; exact ⟨ht,by simp⟩
  · exact h.plan
  · exact fun _ => h.reset (by simp)
  · exact fun s hs h' => h.test s hs (he _ _ h')
  · intro u hu; cases hu; exact h.near p rfl
  · exact fun s hs h' => h.scoredGap s hs (he _ _ h')
  exact h.gap

theorem Prefix.rest (h : Prefix f B i l n c (some p)) (hn : p.loc+1 ≠ i+l.length) :
    Closed f B i l n c := by
  have hf : Far (i+l.length) (some p) := by simpa [Far]
  simpa only [end_far hf] using h.reset (by simp)

theorem Prefix.score (h : Prefix f B i l n c (some p)) (hn : p.loc+1 ≠ i+l.length)
    (hs : ready f s) (ht : Seen f B (i+l.length) (some p) s) :
    Done f B i l n (c-(1-beta)) s := by
  have hf : Far (i+l.length) (some p) := by simpa [Far]
  simpa only [end_far hf] using h.test _ hs ht

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
