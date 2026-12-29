module

public import FixedModulusAsymptotics.Lower.Operators.ArrowBlocks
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

def chain : ℕ → ℕ → Op
  | n,0 => R p n
  | n,j+1 => (shift (j+1) (R p (n-(j+1)))).comp (chain n j)

@[simp] theorem shift_cons (j : ℕ) (M : Op) (f : V) (x : ℕ) (l : Row) :
    shift (j+1) M f (x::l) = shift j M (fun v => f (x::v)) l := rfl

theorem chain_cons (n j : ℕ) (f : V) (x : ℕ) (l : Row) :
    chain p n (j+1) f (x::l) =
      chain p (n-1) j (fun v => R p n f (x::v)) l := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [chain,LinearMap.comp_apply,shift_cons]
    conv_rhs => rw [chain,LinearMap.comp_apply]
    simp only [ih,show n-1-(j+1) = n-(j+1+1) by omega]

theorem D_formula (n j : ℕ) (f : V) :
    D p n j f = p.z^j • T p j (chain p n j f) := by
  induction j generalizing n f with
  | zero => simp [D,chain,T]
  | succ j ih =>
    have hh : tailOp (D p (n-1) j) (R p n f) =
        p.z^j • tailOp (T p j) (chain p n (j+1) f) := by
      ext l
      cases l with
      | nil => change (0:ℝ) = _ * 0; simp
      | cons a l => simp only [tail_cons,ih,Pi.smul_apply,chain_cons]
    rw [D,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,hh,map_smul,
      smul_smul,pow_succ']
    rfl

/-- Suffix recurrence for the blocks of the full trace operator. -/
def flow (n c : ℕ) (f : V) : ℕ → V
  | 0 => R p n (T p n (pick c 0 f))
  | j+1 => shift (j+1) (R p (n-(j+1)))
      (shift (j+1) (T p (n-(j+1))) (pick c (j+1) f) + p.z • flow n c f j)

def past (n c : ℕ) (f : V) (j : ℕ) : V
  | [] => 0
  | a::l => flow p (n-1) c (fun w => f (a::w)) j l

theorem flow_split (n c : ℕ) (f : V) (j : ℕ) :
    flow p n c f (j+1) = past p n c f j +
      p.z^(j+1) • chain p n (j+1) (T p n (pick c 0 f)) := by
  induction j with
  | zero =>
    rw [flow,map_add,map_smul,pow_one]
    congr 1
  | succ j ih =>
    rw [flow,ih,smul_add,← add_assoc,map_add,map_smul,map_smul,smul_smul,pow_succ' _ (j+1)]
    congr 1
    ext l
    cases l with
    | nil => rfl
    | cons a l =>
      rw [shift_cons,past,flow]
      simp only [Pi.add_apply,shift_cons,pick,put,Pi.smul_apply,past,
        show n-1-(j+1) = n-(j+1+1) by omega]
      rfl

theorem full_block (j : ℕ) (f : V) (hj : j ≤ n) (hl : l.length = n) (hc : Small c l) :
    T p (n+1) f (put j c l) = T p j (flow p n c f j) l := by
  induction j generalizing l n f with
  | zero =>
    rw [put,T_eq,at_zero p _ hl hc]
    rfl
  | succ j ih =>
    rw [T_eq,arrow_block p _ _ hj hl hc,D_formula,flow_split,map_add,map_smul,Pi.add_apply]
    have he : pick c 0 (tailOp (T p n) f) = T p n (pick c 0 f) := rfl
    rw [he,T_eq p j (past p n c f j)]
    congr 1
    apply W_local
    intro k hk
    have hh := hk.length_eq.trans hl
    cases k with
    | nil => simp at hh; omega
    | cons a k =>
      simp only [List.length_cons] at hh
      have hk' : Small c k := fun x hx => hc.perm hk x (by simp [hx])
      simp only [pick,put,tail_cons,past]
      simpa only [show n-1+1 = n by omega] using
        ih (n := n-1) (fun w => f (a::w)) (by omega) (by omega : k.length = n-1) hk'

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
