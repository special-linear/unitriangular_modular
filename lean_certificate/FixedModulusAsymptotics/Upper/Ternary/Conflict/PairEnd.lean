module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Passed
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


theorem finish_or_alter (h : Prefix f B i l n c (some p)) (hn : p.loc+1 ≠ i+l.length)
    (hz : f z ≠ 0) (hk : (graph B).keep p (i+l.length) (f z) = false) (hs : ready f s) :
    Done f B i (l++[z]) (n+1) (c+beta) s ∨
      (s.Y (i+l.length) ≠ 0 ∧ Done f B i l n (c-(1-beta)) s) := by
  let j := i+l.length
  let v := prefer (f s.H) (f z)
  have hv : v ≠ 0 := (prefer_spec _ _ hs hz).1
  by_cases hx : s.Y j+v = 0
  · rcases match_signal B (f s.H) s.Y _ hk hn v 0 hv with ht|ht
    · have he : Seen f B j (some p) (step B j z s v) := by rw [Seen,phase]; exact ht
      have hh := (h.score hn (left_ready f B j z s hs hz) he).thenPack (slot f B j z s v hv hs)
      left; refine hh.mono ?_
      simp only [paid,hx,ite_true,Nat.cast_one]; linarith
    have he : Seen f B j (some p) (step B j z s 0) := by rw [Seen,phase]; exact ht
    rw [step_zero] at he
    exact .inr ⟨fun h0 => hv (by rw [show s.Y j = 0 from h0,zero_add] at hx; exact hx),
      h.score hn hs he⟩
  left
  refine (preferred (h.rest hn).accept hz hs).mono ?_
  change s.Y (i+l.length) + prefer (f s.H) (f z) ≠ 0 at hx
  simp [paid,hx,beta]; norm_num

theorem Prefix.hit (h : Prefix f B i l n c (some p)) (hz : f z ≠ 0)
    (hk : (graph B).keep p (i+l.length) (f z) = false) :
    Prefix f B i (l++[z]) (n+1) (c+beta) none := by
  by_cases hn : p.loc+1 = i+l.length
  · exact ((h.near p rfl hn).pair hz).nothing
  have he : i+(l++[z]).length = i+l.length+1 := by simp [add_assoc]
  constructor
  · simp [Valid]
  · rw [end_far (by simp [Far])]
    constructor
    · intro s t l' n' c' hs hp
      rcases finish_or_alter h hn hz hk hs with h0|⟨hx,h0⟩
      · exact h0.thenPack hp
      rw [he] at hp
      have hh := alter_then f B (i+l.length) z s t l' n' c' hs hz hx hp
      rw [step_zero] at hh
      have hu := h0.thenPack hh
      rw [List.append_assoc,List.singleton_append,show n+1+n' = n+(n'+1) by omega]
      exact hu.mono (by linarith)
    exact .inr ⟨l,z,n,rfl,rfl,hz,by rw [add_sub_cancel_right]; exact h.rest hn⟩
  · simp
  · simp [Seen,Conflict.test]
  · simp
  · simp [Seen,Conflict.test]
  intro s hs
  obtain ⟨v,hv,hv'⟩ := clean (s.Y (i+l.length+1))
  have hr := Ready_gap (B := B) s hs (i+l.length+1) v
  rcases finish_or_alter h hn hz hk hr with h0|⟨hx,h0⟩
  · exact h0.zero he hs hv hv'
  rw [List.append_assoc,List.singleton_append]
  exact (h0.thenPack (promote f B (i+l.length) z s v hv hv' hs hz hx)).mono
    (by norm_num [beta])

theorem Prefix.start (h : Prefix f B i l n c none) (hz : f z ≠ 0) :
    Prefix f B i (l++[z]) (n+1) (c+(1-beta)) (some ⟨i+l.length,f z,hz,[]⟩) := by
  apply wait h (by simp [Far]) hz (by simp)
  intro s hs ht hc v
  rw [Seen,test_some,form_start B _ _ le_rfl,hc] at ht
  simp at ht

theorem Prefix.chain (h : Prefix f B i l n c (some p)) (hz : f z ≠ 0)
    (hk : (graph B).keep p (i+l.length) (f z)) :
    Prefix f B i (l++[z]) (n+1) (c+(1-beta)) (some ⟨i+l.length,f z,hz,p.loc::p.old⟩) := by
  have hf : Far (i+l.length) (some p) := by
    have hh := (Bool.and_eq_true_iff.mp hk).1
    simp [Graph.clear,graph] at hh
    simpa [Far] using hh.1
  obtain ⟨hp,ho⟩ := h.valid p rfl
  apply wait h hf hz
  · intro a ha; rcases List.mem_cons.mp ha with rfl|ha
    · exact hp
    exact (ho _ ha).trans hp
  intro s hs ht hc v
  rw [Seen,phase]
  apply carry B h.valid (f s.H) s.Y _ hz hk _ hc
  simpa [Seen,Graph.next,hz,hk] using ht

def singlePrice (B : Columns) (i : ℕ) (q : Q) (x : R) :=
  (1-beta)*(nz x:ℚ) - (graph B).points i q x

theorem Prefix.single (h : Prefix f B i l n c q) (z : Col) :
    Prefix f B i (l++[z]) (n+1) (c+singlePrice B (i+l.length) q (f z))
      ((graph B).next (i+l.length) q (f z)) := by
  by_cases hz : f z = 0
  · simpa [singlePrice,nz,Graph.next,Graph.points,hz,Graph.score,Graph.back,endCost] using
      h.invisible hz
  cases q with
  | none =>
    simpa [singlePrice,nz,Graph.next,Graph.points,hz,Graph.score,Graph.back] using h.start hz
  | some p =>
    by_cases hk : (graph B).keep p (i+l.length) (f z)
    · simpa [singlePrice,nz,Graph.next,Graph.points,hz,Graph.score,Graph.back,hk] using h.chain hz hk
    simpa [singlePrice,nz,Graph.next,Graph.points,hz,Graph.score,Graph.back,hk,w,
      show 1 - beta - (1-2*beta) = beta by ring] using h.hit hz (by simpa using hk)

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
