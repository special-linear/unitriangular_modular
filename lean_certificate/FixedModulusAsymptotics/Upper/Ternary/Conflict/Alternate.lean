module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Paint
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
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

variable (f : Read) (B : Columns)


theorem left_ready (j : ℕ) (z : Col) (s : Sum) (hs : ready f s) (hz : f z ≠ 0) :
    ready f (step B j z s (prefer (f s.H) (f z))) := by
  rw [ready,phase]
  exact (prefer_spec _ _ hs hz).2.1

theorem alt3 : ∀ h r : R, h ≠ 0 → r ≠ 0 →
    r - -prefer h r * h = -r := by decide

theorem alter (j : ℕ) (z y : Col) (s : Sum) (hs : ready f s) (hz : f z ≠ 0)
    (hx : s.Y j ≠ 0) :
    ∃ u, SweepPlan f B j [z] (step B j z s 0) s y (y + (-f z) • u) [u] 1 := by
  let a := -prefer (f s.H) (f z)
  have ha : a ≠ 0 := neg_ne_zero.mpr (prefer_spec _ _ hs hz).1
  have ht := neg_ne_zero.mpr hz
  have he : f (entry z s 0 a) = -f z := by
    rw [project_entry,zero_mul,add_zero]
    exact alt3 _ _ hs hz
  have hh := single f B j z y s 0 a (-f z) ha ht
  have hp : surcharge f j z s ⟨0,a,-f z⟩ = 1 := by
    simp [surcharge,miss,he,paid,hx,Ne.symm ha]
  rw [hp] at hh
  exact ⟨_,hh⟩

theorem alter_then (j : ℕ) (z : Col) (s t : Sum) (l : List Col) (c : ℕ) (p : ℚ)
    (hs : ready f s) (hz : f z ≠ 0) (hx : s.Y j ≠ 0)
    (h : Pack f B (j+1) l s t c p true) :
    Pack f B j (z::l) (step B j z s 0) t (c+1) (p+1) false := by
  intro y _
  obtain ⟨u,hu⟩ := alter f B j z y s hs hz hx
  obtain ⟨o,n,d,ha,hb,hc⟩ := h (y+(-f z) • u) (by simp)
  refine ⟨_,_,_,hu.append f B (l' := l) ha,.single _ hb,?_⟩
  push_cast; linarith

theorem step_zero (j : ℕ) (z : Col) (s : Sum) : step B j z s 0 = s := by
  have he : add B s.Y j 0 = s.Y := by funext k; simp [Conflict.add]
  simp [step,he]

theorem promote (j : ℕ) (z : Col) (s : Sum) (v : R) (hv : v ≠ 0)
    (hc : s.Y (j+1)+v ≠ 0) (hs : ready f s) (hz : f z ≠ 0)
    (hx : (step B (j+1) 0 s v).Y j ≠ 0) :
    Pack f B j [z,0] (step B (j+1) 0 s v) s 1 (1-beta) false := by
  let r := step B (j+1) 0 s v
  have hr : r.H = s.H := by simp [r,step]
  intro y hy
  have he : y = reset f s := by rw [hy rfl]; simp [reset,step]
  obtain ⟨u,hu⟩ := alter f B j z y r (by rwa [ready,hr]) hz hx
  rw [step_zero] at hu
  have hh := ordinary f B (j+1) 0 (y+(-f z) • u) s v hv hs
  have ha : emit f (y+(-f z) • u) (entry 0 s v v) =
      (-(-v*f s.H) * (-f z)) • u := by
    rw [emit,ordinary_entry _ _ _ hv,map_smul,smul_eq_mul,smul_add,he,reset,smul_smul,
      mul_assoc,inv3 _ hs,mul_one,smul_smul,neg_mul,neg_smul]
    module
  rw [ha,show paid (s.Y (j+1)+v) = 0 by simp [paid,hc]] at hh
  refine ⟨_,_,_,hu.append f B (l' := [0]) hh,.double _ _ ?_ .nil,?_⟩
  · exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hv) hs)) (neg_ne_zero.mpr hz)
  · norm_num

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
