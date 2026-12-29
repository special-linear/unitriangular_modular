module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Alternate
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


def Same (z u : Col) := ∃ b : R, b ≠ 0 ∧ u = b • z

def Duo (j : ℕ) (z u : Col) (r s : Sum) (cost : ℕ) :=
  ∀ y, ∃ a b n, n ≤ cost ∧ SweepPlan f B j [z,u] r s y (reset f s) [a,b] n ∧
    (Same z u → y = reset f r → Same a b)

theorem Duo.pair {j : ℕ} {z u : Col} {r s : Sum} {n : ℕ}
    (h : Duo f B j z u r s n) : Pack f B j [z,u] r s 2 n true := by
  intro y _
  obtain ⟨a,b,k,hk,hh,_⟩ := h y
  exact ⟨_,_,_,hh,.single _ (.single _ .nil),by simpa⟩

theorem Duo.keep {j : ℕ} {z u : Col} {r s : Sum} {n : ℕ}
    (h : Duo f B j z u r s n) (hu : Same z u) : Pack f B j [z,u] r s 1 (n-beta) false := by
  intro y hy
  obtain ⟨a,b,k,hk,hh,he⟩ := h y
  obtain ⟨t,ht,rfl⟩ := he hu (hy rfl)
  exact ⟨_,_,_,hh,.double _ _ ht .nil,by simp [hk]⟩

theorem smooth (j : ℕ) (z u : Col) (s : Sum) (v w : R)
    (hv : v ≠ 0) (hw : w ≠ 0) (hs : ready f s)
    (hr : ready f (step B (j+1) u s w))
    (hl : ready f (step B j z (step B (j+1) u s w) v)) :
    Duo f B j z u (step B j z (step B (j+1) u s w) v) s
      (paid ((step B (j+1) u s w).Y j + v) + paid (s.Y (j+1)+w)) := by
  let r := step B (j+1) u s w
  let l := step B j z r v
  intro y
  have ha := ordinary f B j z y r v hv hr
  have hb := ordinary f B (j+1) u (reset f r) s w hw hs
  refine ⟨_,_,_,le_rfl,ha.append f B (l' := [u]) hb,?_⟩
  rintro ⟨a,hn,hu⟩ rfl
  rw [ordinary_out f B _ _ _ _ hv hl,ordinary_out f B _ _ _ _ hw hr]
  have hel : f r.H • z - f z • r.H = f s.H • z - f z • s.H := by
    unfold r
    rw [phase,hu,map_smul,smul_eq_mul]
    simp only [step]
    module
  change Same (f l.H • (f r.H • z - f z • r.H)) (f r.H • (f s.H • u - f u • s.H))
  have her : f s.H • u - f u • s.H = a • (f s.H • z - f z • s.H) := by
    rw [hu,map_smul,smul_eq_mul]; module
  refine ⟨f r.H * a * f l.H,mul_ne_zero (mul_ne_zero hr hn) hl,?_⟩
  rw [hel,her,smul_smul,smul_smul,mul_assoc _ (f l.H),inv3 _ hl,mul_one]

theorem reverse_sign : ∀ h r x : R, h ≠ 0 → r ≠ 0 → x + prefer h r = 0 →
    h + -prefer h r * r = 0 ∧ x + -prefer h r ≠ 0 := by decide


theorem keep_sign : ∀ h r w a : R, h ≠ 0 → r ≠ 0 → w ≠ 0 → a ≠ 0 →
    h + w*(a*r) = 0 → -(-w*h)*r = -a := by decide

theorem flip (j : ℕ) (z u : Col) (s : Sum) (v w : R)
    (hv : v ≠ 0) (hw : w ≠ 0) (hs : ready f s)
    (hr : f (step B (j+1) u s w).H = 0) (hz : f z ≠ 0)
    (hx : (step B (j+1) u s w).Y j + v ≠ 0) (hx' : s.Y (j+1) + w ≠ 0) :
    Duo f B j z u (step B j z (step B (j+1) u s w) v) s 1 := by
  let r := step B (j+1) u s w
  have he : f (entry z r v v) = 0 := by
    rw [ordinary_entry _ _ _ hv,map_smul,hr,smul_zero]
  intro y
  have ha := single f B j z y r v v (f z) hv hz
  have hb := ordinary f B (j+1) u (move f y (entry z r v v) (f z)) s w hw hs
  have hp : surcharge f j z r ⟨v,v,f z⟩ = 1 := by
    simp [surcharge,miss,paid,he,show r.Y j + v ≠ 0 from hx,Ne.symm hz]
  rw [hp] at ha
  rw [show paid (s.Y (j+1)+w) = 0 by simp [paid,hx']] at hb
  refine ⟨_,_,_,le_rfl,ha.append f B (l' := [u]) hb,?_⟩
  rintro ⟨a,hn,hu⟩ rfl
  have hm : move f (reset f (step B j z r v)) (entry z r v v) (f z) = f z • z := by
    rw [move,emit,he,zero_smul,sub_zero,ordinary_entry _ _ _ hv,reset,phase,hr,zero_add]
    change (v*f z) • (r.H + v • z) + f z • (-v • r.H) = _
    rw [smul_add,smul_smul,mul_right_comm,inv3 _ hv,one_mul]
    module
  have hb' : -(-w*f s.H)*f z = -a := by
    apply keep_sign _ _ _ _ hs hz hw hn
    rw [phase,hu,map_smul,smul_eq_mul] at hr
    exact hr
  refine ⟨w*v,mul_ne_zero hw hv,?_⟩
  rw [hm,emit,emit,he,zero_smul,sub_zero,ordinary_entry _ _ _ hv,
    ordinary_entry _ _ _ hw,map_smul,smul_eq_mul,smul_smul,sub_eq_add_neg,← neg_smul,
    ← neg_mul,hb',smul_smul,show w*v * -v = -w by rw [mul_neg,mul_assoc,inv3 v hv,mul_one]]
  have ha' : -w • r.H = -w • s.H + (-a) • z := by
    change -w • (s.H + w • u) = _
    rw [smul_add,smul_smul,neg_mul,inv3 _ hw,hu,smul_smul,neg_mul,one_mul]
  exact ha'.symm

theorem together (j : ℕ) (z u : Col) (s : Sum) (hs : ready f s)
    (hz : f z ≠ 0) (hu : f u ≠ 0) :
    ∃ r, ready f r ∧ Duo f B j z u r s 1 := by
  let w := prefer (f s.H) (f u)
  have hw : w ≠ 0 := (prefer_spec _ _ hs hu).1
  by_cases h : s.Y (j+1) + w = 0
  · obtain ⟨hr,hx⟩ := reverse_sign _ _ _ hs hu h
    let r := step B (j+1) u s (-w)
    obtain ⟨v,hv,hv'⟩ := clean (r.Y j)
    have he : f r.H = 0 := (phase f B _ _ _ _).trans hr
    refine ⟨_,?_,flip f B j z u s v (-w) hv (neg_ne_zero.mpr hw) hs he hz hv' hx⟩
    rw [ready,phase,he,zero_add]; exact mul_ne_zero hv hz
  let r := step B (j+1) u s w
  have hr : ready f r := left_ready f B _ _ _ hs hu
  let v := prefer (f r.H) (f z)
  have hv : v ≠ 0 := (prefer_spec _ _ hr hz).1
  have hl := left_ready f B j z r hr hz
  refine ⟨_,hl,?_⟩
  intro y
  obtain ⟨a,b,n,hn,hp,hq⟩ := smooth f B j z u s v w hv hw hs hr hl y
  refine ⟨a,b,n,?_,hp,hq⟩
  rw [show paid (s.Y (j+1)+w) = 0 by simp [paid,h],add_zero] at hn
  exact hn.trans (paid_le _)

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
