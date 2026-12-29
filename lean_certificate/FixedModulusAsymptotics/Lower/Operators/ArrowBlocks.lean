module

public import FixedModulusAsymptotics.Lower.Operators.Locality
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

namespace Traces

namespace Path

open Finset

noncomputable section

set_option maxHeartbeats 600000


variable (p : Data) {n j c : ℕ} {l : Row}

def Small (c : ℕ) (l : Row) := ∀ a ∈ l, a < c

theorem Small.perm (h : Small c l) {k : Row} (hk : k.Perm l) : Small c k :=
  fun a ha => h a (hk.mem_iff.mp ha)

def put : ℕ → ℕ → Row → Row
  | 0,c,l => c::l
  | _+1,c,[] => [c]
  | j+1,c,a::l => a::put j c l

def pick (c j : ℕ) (f : V) : V := fun l => f (put j c l)

theorem at_zero (f : V) (hl : l.length = n) (hc : Small c l) :
    W p (n+1) f (c::l) = R p n (pick c 0 f) l := by
  by_cases hn : n = 0
  · rw [hn,W_eq,R_eq,tail_cons]
    simp [W,pick,put]
  apply R_unique p n (g := fun w => W p (n+1) f (c::w))
  intro k hk
  rw [W_eq p n f (c::k),tail_cons]
  refine congrArg (f (c::k) + ·) ?_
  let g : V := fun w => W p (n+1) f (c::w)
  change _ = p.y * W p n g k
  rw [← smul_eq_mul,← Pi.smul_apply,← map_smul]
  apply W_local p n
  intro u hu
  have he := hu.trans hk
  have hn' := he.length_eq.trans hl
  cases u with
  | nil =>
    simp at hn'; omega
  | cons a u =>
    have ha := hc.perm he a (by simp)
    simp [ha.not_gt,g]

/-- The extra contribution from the first column of the arrow. The
first argument counts the labels other than the maximum. -/
def D : ℕ → ℕ → Op
  | n,0 => R p n
  | n,j+1 => p.z • ((W p (j+1)).comp ((tailOp (D (n-1) j)).comp (R p n)))

theorem D_local (n j : ℕ) : Local (D p n j) := by
  induction j generalizing n with
  | zero => exact R_local p n
  | succ j ih => exact ((W_local p _).comp ((ih _).tail.comp (R_local p n))).smul _

theorem arrow_block (j : ℕ) (f : V) (hj : j ≤ n) (hl : l.length = n) (hc : Small c l) :
    W p (n+1) f (put j c l) =
      W p j (pick c j f) l + D p n j (pick c 0 f) l := by
  induction j generalizing l n f with
  | zero =>
    rw [put,at_zero p f hl hc]
    simp [W,D]
  | succ j ih =>
    let g : V := pick c (j+1) (W p (n+1) f)
    let u : V := tailOp (D p (n-1) j) (R p n (pick c 0 f))
    have he : g l = W p (j+1) (pick c (j+1) f + p.z • u) l := by
      apply W_unique
      intro k hk
      have hh := hk.length_eq.trans hl
      cases k with
      | nil => simp at hh; omega
      | cons a k =>
        simp only [List.length_cons] at hh
        have ha := hc.perm hk a (by simp)
        have hk' : Small c k := fun x hx => hc.perm hk x (by simp [hx])
        let v : V := fun w => X p (W p (n+1) f) (a::w)
        have hv : W p n v (put j c k) =
            W p j (pick c j v) k + D p (n-1) j (pick c 0 v) k := by
          simpa only [show n-1+1 = n by omega] using
            ih (n := n-1) v (by omega) (by omega : k.length = n-1) hk'
        have hd : D p (n-1) j (pick c 0 v) k =
            p.z * D p (n-1) j (fun w => R p n (pick c 0 f) (a::w)) k := by
          have hp : pick c 0 v = p.z • (fun w => W p (n+1) f (c::a::w)) := by
            ext w; simp [pick,v,put,ha]
          rw [hp,map_smul,Pi.smul_apply,smul_eq_mul]
          congr 1
          apply D_local
          intro w hw
          exact at_zero p f (((hw.cons a).trans hk).length_eq.trans hl)
            (hc.perm ((hw.cons a).trans hk))
        have hw : W p j (pick c j v) k = W p j (fun w => X p g (a::w)) k := by
          cases j with
          | zero => rfl
          | succ j =>
            apply W_local
            intro w hw
            have he := hw.length_eq
            cases w with
            | nil => simp at he; omega
            | cons b w => simp [v,pick,put,g]
        rw [hd,hw] at hv
        change W p (n+1) f (a::put j c k) = (f (a::put j c k) +
          p.z * D p (n-1) j (fun w => R p n (pick c 0 f) (a::w)) k) +
          W p j (fun w => X p g (a::w)) k
        rw [W_eq,tail_cons,add_right_comm,add_assoc]
        exact congrArg (f (a::put j c k) + ·) hv
    change g l = _
    rw [he,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
    rfl

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
