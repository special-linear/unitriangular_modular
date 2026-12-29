module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Regular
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

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}

variable {L N b t : ℕ} {u v w : ℚ}

variable {x y : List Col} {z : Col} {Z : Columns}


inductive Wipe : List Col → List Col → List Col → ℕ → Prop where
  | nil (x : List Col) : Wipe x [] [] 0
  | skip {x l o : List Col} {n : ℕ} (z : Col) :
    Wipe (x++[z]) l o n → Wipe x (z::l) (z::o) n
  | erase {x l o : List Col} {n : ℕ} (z : Col) (hz : z ∈ span x) :
    Wipe (x++[0]) l o n → Wipe x (z::l) (0::o) (n+1)

theorem Wipe.size (h : Wipe x l o n) : o.length = l.length ∧ n ≤ l.length := by
  induction h with
  | nil => exact ⟨rfl,le_rfl⟩
  | skip _ _ ih => exact ⟨congrArg Nat.succ ih.1,Nat.le_succ_of_le ih.2⟩
  | erase _ _ _ ih => exact ⟨congrArg Nat.succ ih.1,Nat.succ_le_succ ih.2⟩

theorem Wipe.held (h : Wipe x l o n) (hl : Held W l) : Held W o := by
  induction h with
  | nil => exact hl
  | skip _ _ ih => rw [held_cons] at hl ⊢; exact ⟨hl.1,ih hl.2⟩
  | erase _ _ _ ih => rw [held_cons] at hl ⊢; exact ⟨W.zero_mem,ih hl.2⟩

theorem prepare (h : Paint l b t) (x : List Col) :
    ∃ o n k a, Wipe x l o n ∧ Regular x o k a ∧ (k < b ∨ (k = b ∧ a = t ∧ n = 0)) := by
  induction h generalizing x with
  | nil => exact ⟨_,_,_,_,.nil _,.nil _,by simp⟩
  | blank h ih =>
    obtain ⟨o,n,k,a,hw,hr,hc⟩ := ih (x++[0])
    exact ⟨_,_,_,_,.skip _ hw,.blank hr,hc⟩
  | single z h ih =>
    by_cases hz : z ∈ span x
    · obtain ⟨o,n,k,a,hw,hr,hc⟩ := ih (x++[0])
      exact ⟨_,_,_,_,.erase z hz hw,.blank hr,by omega⟩
    obtain ⟨o,n,k,a,hw,hr,hc⟩ := ih (x++[z])
    exact ⟨_,_,_,_,.skip _ hw,.one z hz hr,by omega⟩
  | double z c hc h ih =>
    by_cases hz : z ∈ span x
    · obtain ⟨o,n,k,a,hw,hr,hc⟩ := ih ((x++[0])++[0])
      have hh : c • z ∈ span (x++[0]) := by
        apply Submodule.smul_mem
        exact (Submodule.span_mono (by intro w hw; simp only [Set.mem_ofPred] at *; simp [hw] :
          {v | v ∈ x} ⊆ {v | v ∈ x++[0]})) hz
      exact ⟨_,_,_,_,.erase z hz (.erase _ hh hw),.blank (.blank hr),by omega⟩
    obtain ⟨o,n,k,a,hw,hr,hcost⟩ := ih ((x++[z])++[c • z])
    rw [List.append_assoc,List.singleton_append] at hr
    exact ⟨_,_,_,_,.skip _ (.skip _ hw),.pair _ hz c hc hr,by omega⟩

theorem regular_cost {c : ℕ} (hp : Paint l b t) (hl : l.length ≤ L)
    (hw : Wipe x l o n) (_hr : Regular x o k c)
    (hc : k < b ∨ (k = b ∧ c = t ∧ n = 0)) :
    ((n*(L*budget 3 L):ℕ):ℚ)+value L k c ≤ value L b t := by
  rcases hc with h|⟨rfl,rfl,rfl⟩
  · have hb : (k:ℚ)+1 ≤ b := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_left hb (fund_pos L)
    have ht : (t:ℚ) ≤ L := by
      have := paint_size hp; exact_mod_cast (show t ≤ L by omega)
    have hn : ((n*(L*budget 3 L):ℕ):ℚ) ≤ (L:ℚ)*(L*budget 3 L:ℕ) := by
      exact_mod_cast Nat.mul_le_mul_right _ (hw.size.2.trans hl)
    unfold value beta
    have he : fund L = (L:ℚ)*(L*budget 3 L:ℕ) + L + 1 := by unfold fund; push_cast; ring
    linarith
  simp

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
