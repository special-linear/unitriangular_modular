module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Shear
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


theorem Wipe.run {tail : List Col} (h : Wipe x l o n) (he : region g p j = y++x++(l++tail))
    (hL : x.length+l.length ≤ L) (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) :
    ∃ H, Fixed a H ∧ Tail j.val H ∧ Reach g H (n*(L*budget 3 L)) ∧
      region H p j = y++x++(o++tail) := by
  induction h generalizing g with
  | nil => exact ⟨_,hg,ht,by simp [Reach],he⟩
  | skip z h ih =>
    obtain ⟨H,hH,hT,hc,ho⟩ := ih (g := g)
      (by simpa [List.append_assoc] using he) (by simp at hL ⊢; omega) hg ht
    exact ⟨_,hH,hT,hc,by simpa [List.append_assoc] using ho⟩
  | erase z hz h ih =>
    rw [List.cons_append] at he
    obtain ⟨A,hA,hT,hc,ho⟩ := wipe_one he hz (by omega : _ ≤ L) hg ht ha
    obtain ⟨H,hH,hT',hc',ho'⟩ := ih (g := A)
      (by simpa [List.append_assoc] using ho) (by simp at hL ⊢; omega) hA hT
    exact ⟨_,hH,hT',(hc.trans hc').weaken (by rw [Nat.succ_mul,add_comm]),
      by simpa [List.append_assoc] using ho'⟩

inductive Pool (L : ℕ) : ℕ → List Col → ℕ → ℕ → Prop where
  | nil : Pool L 0 [] 0 0
  | push {l o : List Col} {b t N k n : ℕ} (hl : l.length ≤ L) (hp : Regular [] l b t)
      (h : Pool L N o k n) : Pool L (N+1) (l++o) (b+k) (t+n)

theorem Book.clean (h : Book L N l u) (he : region g p j = y++l)
    (hw : Held W l) (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) :
    ∃ H n o b t, Fixed a H ∧ Tail j.val H ∧ Reach g H n ∧
      region H p j = y++o ∧ Held W o ∧ Pool L N o b t ∧ (n:ℚ)+value L b t ≤ u := by
  induction h generalizing g y with
  | nil => exact ⟨_,0,[],0,0,hg,ht,fun _ h => h,he,hw,.nil,by simp [value]⟩
  | @push l o b t N v hL hp h ih =>
    obtain ⟨z,m,k,r,hm,hr,hc⟩ := prepare hp []
    rw [held_append] at hw
    obtain ⟨A,hA,hT,hc',ho⟩ := hm.run (y := y) (tail := o) (j := j) (p := p) (L := L)
      (by simpa using he) (by simpa) hg ht ha
    rw [List.append_nil,← List.append_assoc] at ho
    obtain ⟨H,n,w,b',t',hH,hT',hc'',ho',hw',hpool,hh⟩ := ih ho hw.2 hA hT
    refine ⟨H,_,z++w,_,_,hH,hT',hc'.trans hc'',by rwa [← List.append_assoc],
      held_append.mpr ⟨hm.held hw.1,hw'⟩,.push (hm.size.1.le.trans hL) hr hpool,?_⟩
    have := regular_cost hp hL hm hr hc
    simp only [value,Nat.cast_add] at *; linarith

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
