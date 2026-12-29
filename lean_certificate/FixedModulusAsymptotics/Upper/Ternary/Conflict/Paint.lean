module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Tap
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


variable (f : Read) (B : Columns)

/-- The labels record the output sites, including nominal tokens.
A representative is allowed to vanish on the tracked rows. -/
inductive Paint : List Col → ℕ → ℕ → Prop where
  | nil : Paint [] 0 0
  | blank {l r d} : Paint l r d → Paint (0::l) r d
  | single {l r d} (z : Col) : Paint l r d → Paint (z::l) (r+1) d
  | double {l r d} (z : Col) (a : R) (ha : a ≠ 0) : Paint l r d →
      Paint (z::(a • z)::l) (r+1) (d+1)

theorem Paint.append {l l' : List Col} {r d r' d' : ℕ}
    (h : Paint l r d) (h' : Paint l' r' d') : Paint (l++l') (r+r') (d+d') := by
  induction h with
  | nil => simpa
  | blank _ ih => exact .blank ih
  | single z _ ih => rw [Nat.add_right_comm]; exact .single z ih
  | double z a ha _ ih =>
    rw [Nat.add_right_comm,Nat.add_right_comm _ 1 d']
    exact .double z a ha ih

/-- A ready segment, optionally accepting an arbitrary input on the left.
The price is adjusted by the number of output doubles. -/
def Pack (j : ℕ) (l : List Col) (r s : Sum) (count : ℕ) (price : ℚ) (free : Bool) :=
  ∀ y, (free = false → y = reset f r) →
    ∃ out n d, SweepPlan f B j l r s y (reset f s) out n ∧
      Paint out count d ∧ (n:ℚ) - beta*d ≤ price

variable {j count count' : ℕ} {r s t : Sum} {free free' : Bool} {price price' : ℚ} {l l' : List Col}

theorem Pack.mono (h : Pack f B j l r s count price free) (hp : price ≤ price') :
    Pack f B j l r s count price' free := by
  intro y hy
  obtain ⟨o,n,d,ha,hb,hc⟩ := h y hy
  exact ⟨o,n,d,ha,hb,hc.trans hp⟩

theorem Pack.append (h : Pack f B j l r s count price free)
    (h' : Pack f B (j+l.length) l' s t count' price' free') :
    Pack f B j (l++l') r t (count+count') (price+price') free := by
  intro y hy
  obtain ⟨o,n,d,ha,hb,hc⟩ := h y hy
  obtain ⟨u,n',d',ha',hb',hc'⟩ := h' _ (fun _ => rfl)
  refine ⟨_,_,_,ha.append f B ha',hb.append hb',?_⟩
  push_cast; linarith

theorem Pack.weaken (h : Pack f B j l r s count price true) :
    Pack f B j l r s count price false := fun y _ => h y (by simp)

theorem empty (j : ℕ) (s : Sum) : Pack f B j [] s s 0 0 false := by
  intro y hy
  obtain rfl := hy rfl
  exact ⟨_,_,_,.nil ..,.nil,by simp⟩

theorem slot (i : ℕ) (z : Col) (s : Sum) (v : R) (hv : v ≠ 0) (hs : ready f s) :
    Pack f B i [z] (step B i z s v) s 1 (paid (s.Y i+v)) true := by
  intro y _
  exact ⟨_,_,_,ordinary f B i z y s v hv hs,.single _ .nil,by simp⟩

theorem hole (i : ℕ) (s : Sum) (v : R) (hv : v ≠ 0) (hs : ready f s)
    (hx : s.Y i + v ≠ 0) :
    Pack f B i [0] (step B i 0 s v) s 0 0 false := by
  intro y hy
  obtain rfl := hy rfl
  have hh := ordinary f B i 0 (reset f (step B i 0 s v)) s v hv hs
  rw [ordinary_out f B _ _ _ _ hv (by simpa [ready,step] using hs)] at hh
  simp only [map_zero,smul_zero,zero_smul,sub_zero] at hh
  exact ⟨_,_,_,hh,.blank .nil,by simp [paid,hx]⟩

theorem clean (z : R) : ∃ v : R, v ≠ 0 ∧ z+v ≠ 0 := by revert z; decide

def prefer (h r : R) := h * r

theorem prefer_spec : ∀ h r : R, h ≠ 0 → r ≠ 0 →
    prefer h r ≠ 0 ∧ h + prefer h r*r ≠ 0 ∧
    ∀ z : R, (z+prefer h r = 0 ↔ h+r*z = 0) := by decide

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
