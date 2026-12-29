module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Splice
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


def Far (j : ℕ) (q : Q) := ∀ p, q = some p → p.loc+1 ≠ j

theorem end_far (h : Far j q) : endCost B j q c = c := by
  cases q with
  | none => simp [endCost,Graph.adjacent]
  | some p => simp [endCost,Graph.adjacent,graph,ind,h p rfl]

theorem Ready_gap (s : Sum) (hs : ready f s) (j : ℕ) (v : R) :
    ready f (step B j 0 s v) := by simpa [ready,step] using hs

theorem preferred (h : Accept f B i l n c) (hz : f z ≠ 0) (hs : ready f s) :
    Done f B i (l++[z]) (n+1)
      (c + (paid (s.Y (i+l.length)+prefer (f s.H) (f z)):ℚ)) s :=
  h (left_ready f B _ _ _ hs hz) (slot f B _ z s _ (prefer_spec _ _ hs hz).1 hs)

theorem Done.zero {v : R} (h : Done f B i l n c (step B j 0 s v))
    (hj : i+l.length = j) (hs : ready f s) (hv : v ≠ 0) (hx : s.Y j+v ≠ 0) :
    Done f B i (l++[0]) n c s := by
  subst j
  simpa using h.thenPack (hole f B _ s v hv hs hx)

theorem Flex.gap (h : Flex f B i l n c) (hz : f z ≠ 0) :
    Closed f B i (l++[z,0]) (n+1) (c+(1-beta)) := by
  intro s hs
  let j := i+l.length
  obtain ⟨v,hv,hv'⟩ := clean (s.Y (j+1))
  have hr := Ready_gap (B := B) s hs (j+1) v
  let r := step B (j+1) 0 s v
  rcases h.2 with h|⟨l',u,k,rfl,rfl,hu,h⟩
  · by_cases hx : r.Y j = 0
    · have hp := preferred h.accept hz hr
      have hh := hp.zero (by simp [j,add_assoc]) hs hv hv'
      simp only [List.append_assoc,List.cons_append,List.nil_append] at hh
      refine hh.mono ?_
      have he := (prefer_spec _ _ hr hz).1
      change c + (paid (r.Y j+_) : ℚ) ≤ _
      simp [paid,hx,he,beta]; norm_num
    exact (h _ hr).thenPack (promote f B j z s v hv hv' hs hz hx)
  have he := h.flex.duo hu hz _ hr
  have hh := he.zero (by simp [j,add_assoc]) hs hv hv'
  simpa only [List.append_assoc,List.cons_append,List.nil_append,add_zero,
    show c-beta+1 = c+(1-beta) by ring] using hh

theorem wait (h : Prefix f B i l n c q) (hf : Far (i+l.length) q)
    (hz : f z ≠ 0) {ls : List ℕ}
    (ho : ∀ a ∈ ls, a < i+l.length)
    (hc : ∀ (s : Sum), ready f s → Seen f B (i+l.length+1)
        (some ⟨i+l.length,f z,hz,ls⟩) s →
      f s.H + f z * s.Y (i+l.length) = 0 →
      ∀ v, Seen f B (i+l.length) q (step B (i+l.length) z s v)) :
    Prefix f B i (l++[z]) (n+1) (c+(1-beta)) (some ⟨i+l.length,f z,hz,ls⟩) := by
  have hp := h.plan
  rw [end_far hf] at hp
  have hj : i+(l++[z]).length = i+l.length+1 := by simp [add_assoc]
  have hb : endCost B (i+(l++[z]).length) (some ⟨i+l.length,f z,hz,ls⟩) (c+(1-beta)) =
      c+1 := by
        have hu : (graph B).adjacent (i+(l++[z]).length) (some ⟨i+l.length,f z,hz,ls⟩) = 1 := by
          rw [hj]; exact ite_eq_left (by simp [graph])
        rw [endCost,hu]; ring
  have he : Closed f B i (l++[z]) (n+1) (c+1) := by
    intro s hs
    apply (preferred hp.1 hz hs).mono
    exact add_le_add le_rfl (by exact_mod_cast paid_le _)
  constructor
  · rw [hj]; intro p hh; cases hh; exact ⟨Nat.lt_succ_self _,ho⟩
  · rw [hb]; exact he.flex
  · rw [hb]; exact fun _ => he
  · rw [hb,hj]
    intro s hs ht
    let j := i+l.length
    let v := prefer (f s.H) (f z)
    by_cases hx : s.Y j+v = 0
    · have hn := hc s hs ht (((prefer_spec _ _ hs hz).2.2 _).mp hx) v
      have hh := (h.test _ (left_ready f B j z s hs hz) hn).thenPack
        (slot f B j z s v (prefer_spec _ _ hs hz).1 hs)
      rw [end_far hf] at hh
      refine hh.mono ?_
      simp only [paid,hx,ite_true,Nat.cast_one]; linarith
    have hh := preferred hp.1 hz hs
    change s.Y (i+l.length)+prefer (f s.H) (f z) ≠ 0 at hx
    refine hh.mono ?_
    simp [paid,hx]; norm_num [beta]; linarith
  · intro p _ _
    exact ⟨l,z,n,rfl,rfl,hz,by rw [add_sub_cancel_right]; exact hp.1⟩
  · rw [hj,add_sub_cancel_right]
    intro s hs ht
    let j := i+l.length
    let p : Last ℕ := ⟨j,f z,hz,ls⟩
    have hu : Valid (some p) (j+1) := by
      intro a ha; cases ha; exact ⟨Nat.lt_succ_self _,ho⟩
    obtain ⟨u,hu,hx,hh⟩ := blank B hu _ _ ht
    let r := step B (j+1) 0 s u
    have hr : ready f r := Ready_gap s hs _ _
    have ht' : Seen f B (j+1) (some p) r := by
      simpa [Seen,r,step,update] using hh
    by_cases h0 : r.Y j+prefer (f r.H) (f z) = 0
    · have h1 := hc r hr ht' (((prefer_spec _ _ hr hz).2.2 _).mp h0) 0
      rw [step_zero] at h1
      have h2 := h.test _ hr h1
      rw [end_far hf] at h2
      have h3 : r.Y j ≠ 0 := by
        intro he
        rw [he,zero_add] at h0
        exact (prefer_spec _ _ hr hz).1 h0
      have h4 := h2.thenPack (promote f B j z s u hu hx hs hz h3)
      simpa [List.append_assoc] using h4
    have h1 := (preferred hp.1 hz hr).zero (by simp [j,add_assoc]) hs hu hx
    change r.Y (i+l.length)+_ ≠ 0 at h0
    simpa [paid,h0] using h1
  intro s hs
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp.gap hz s hs

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
