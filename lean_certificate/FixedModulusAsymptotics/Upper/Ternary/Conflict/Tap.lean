module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.Conflict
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


abbrev Read := Col →ₗ[R] R

/-- State of the two suffix sums. The first is used by the left column,
the second by the remaining tracked rows. -/
structure Sum where
  Y : Col
  H : Col

structure Tap where
  v : R
  a : R
  t : R

variable (f : Read) (B : Columns)

def entry (z : Col) (s : Sum) (v a : R) :=
  z - a • (s.H + v • z)

def step (i : ℕ) (z : Col) (s : Sum) (v : R) : Sum :=
  ⟨add B s.Y i v,s.H + v • z⟩

def ready (s : Sum) := f s.H ≠ 0

def reset (s : Sum) := f s.H • s.H

def emit (y u : Col) := u - f u • y

def move (y u : Col) (t : R) := y + t • emit f y u

def paid (x : R) := if x = 0 then (1:ℕ) else 0
def miss (x y : R) := if x = y then (0:ℕ) else 1

def surcharge (j : ℕ) (z : Col) (s : Sum) (x : Tap) :=
  miss x.v x.a + paid (s.Y j + x.v) + miss (f (entry z s x.v x.a)) x.t

/-- A sweep segment is read from the right for the column and from
the left for the row. The count excludes three taps per position. -/
inductive SweepPlan : ℕ → List Col → Sum → Sum → Col → Col → List Col → ℕ → Prop where
  | nil (j : ℕ) (s : Sum) (y : Col) : SweepPlan j [] s s y y [] 0
  | cons {j : ℕ} {l out : List Col} {z y u : Col} {s r : Sum} {n : ℕ} (x : Tap)
      (ha : x.a ≠ 0) (ht : x.t ≠ 0)
      (h : SweepPlan (j+1) l s r (move f y (entry z s x.v x.a) x.t) u out n) :
      SweepPlan j (z::l) (step B j z s x.v) r y u
        (emit f y (entry z s x.v x.a)::out) (surcharge f j z s x + n)

theorem SweepPlan.length {j : ℕ} {l out : List Col} {s r : Sum} {y u : Col}
    {n : ℕ} (h : SweepPlan f B j l s r y u out n) : out.length = l.length := by
  induction h <;> simp_all only [List.length_cons]

theorem SweepPlan.append {j : ℕ} {l l' out out' : List Col} {s r t : Sum} {y u w : Col}
    {n k : ℕ} (h : SweepPlan f B j l s r y u out n)
    (hh : SweepPlan f B (j+l.length) l' r t u w out' k) :
    SweepPlan f B j (l++l') s t y w (out++out') (n+k) := by
  induction h with
  | nil => exact (by simpa using hh)
  | @cons j l out z y u s r n x ha ht h ih =>
    rw [List.cons_append,List.cons_append,Nat.add_assoc]
    exact .cons x ha ht (ih (by rwa [List.length_cons,← Nat.add_assoc,add_right_comm] at hh))

theorem inv3 : ∀ x : R, x ≠ 0 → x*x = 1 := by decide

theorem emit_zero {y u : Col} (h : f y = 1) : f (emit f y u) = 0 := by
  simp [emit,h]

theorem reset_one {s : Sum} (h : ready f s) : f (reset f s) = 1 := by
  simpa [reset] using inv3 _ h

theorem phase (j : ℕ) (z : Col) (s : Sum) (v : R) :
    f (step B j z s v).H = f s.H + v*f z := by simp [step]

theorem project_entry (z : Col) (s : Sum) (v a : R) :
    f (entry z s v a) = f z - a*(f s.H + v*f z) := by simp [entry,mul_add]

theorem tap_reset (y u : Col) (t : R) (ht : t ≠ 0) (he : f u = t) :
    move f y u t = t • u := by
  rw [move,emit,he,smul_sub,smul_smul,inv3 _ ht,one_smul]
  abel

theorem ordinary_entry (z : Col) (s : Sum) (v : R) (hv : v ≠ 0) :
    entry z s v v = (-v) • s.H := by
  rw [entry,smul_add,smul_smul,inv3 _ hv,one_smul,neg_smul]
  abel

theorem ordinary_reset (z y : Col) (s : Sum) (v : R) (hv : v ≠ 0) (hs : ready f s) :
    move f y (entry z s v v) (-v*f s.H) = reset f s := by
  rw [ordinary_entry _ _ _ hv,tap_reset f _ _ _ (mul_ne_zero (neg_ne_zero.mpr hv) hs)
    (by simp),smul_smul,show -v*f s.H * -v = f s.H by
      rw [mul_right_comm,neg_mul_neg,inv3 _ hv,one_mul]]
  rfl

theorem single (j : ℕ) (z y : Col) (s : Sum) (v a t : R) (ha : a ≠ 0) (ht : t ≠ 0) :
    SweepPlan f B j [z] (step B j z s v) s y (move f y (entry z s v a) t)
      [emit f y (entry z s v a)] (surcharge f j z s ⟨v,a,t⟩) :=
  SweepPlan.cons (f := f) (B := B) (j := j) (z := z) (s := s) (y := y) ⟨v,a,t⟩ ha ht
    (.nil (j+1) s (move f y (entry z s v a) t))

theorem ordinary (j : ℕ) (z y : Col) (s : Sum) (v : R) (hv : v ≠ 0) (hs : ready f s) :
    SweepPlan f B j [z] (step B j z s v) s y (reset f s)
      [emit f y (entry z s v v)] (paid (s.Y j + v)) := by
  have he := single f B j z y s v v (-v*f s.H) hv (mul_ne_zero (neg_ne_zero.mpr hv) hs)
  rw [ordinary_reset f _ _ _ _ hv hs] at he
  have hh : surcharge f j z s ⟨v,v,-v*f s.H⟩ = paid (s.Y j + v) := by
    simp [surcharge,ordinary_entry _ _ _ hv,miss]
  rwa [hh] at he


theorem ordinary_out (j : ℕ) (z : Col) (s : Sum) (v : R) (hv : v ≠ 0)
    (ht : ready f (step B j z s v)) :
    emit f (reset f (step B j z s v)) (entry z s v v) =
      f (step B j z s v).H • (f s.H • z - f z • s.H) := by
  let t := f s.H + v * f z
  have hh : t*t=1 := inv3 _ (by rw [show t = f (step B j z s v).H from (phase f B j z s v).symm]; exact ht)
  have he : emit f (reset f (step B j z s v)) (entry z s v v) =
      (-v - (-v*f s.H)*t) • s.H - ((-v*f s.H)*t*v) • z := by
    rw [ordinary_entry _ _ _ hv,emit,reset,phase,map_smul,smul_eq_mul]
    change (-v) • s.H - (-v*f s.H) • (t • (s.H + v • z)) = _
    rw [smul_smul,smul_add,smul_smul,← sub_sub,← sub_smul]
  have hx : -v - (-v*f s.H)*t = -(t*f z) := by
    calc
      _ = -v*(t*t) - (-v*f s.H)*t := by rw [hh,mul_one]
      _ = -(v*v)*(t*f z) := by unfold t; ring
      _ = _ := by rw [inv3 _ hv]; ring
  have hy : (-v*f s.H)*t*v = -(t*f s.H) := by
    rw [show (-v*f s.H)*t*v = -(v*v)*(t*f s.H) by ring,inv3 _ hv]
    ring
  rw [he,hx,hy,phase,smul_sub,smul_smul,smul_smul,neg_smul,neg_smul]
  unfold t
  abel

theorem paid_le (x : R) : paid x ≤ 1 := by unfold paid; split <;> omega

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
