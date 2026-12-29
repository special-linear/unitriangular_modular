module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Restart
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


/-- A rank loss pays for one entire block reduction and all its lost credits. -/
def fund (L : ℕ) : ℚ := L*(L*budget 3 L:ℕ) + (L:ℚ) + 1
def value (L b t : ℕ) := fund L*b-beta*t
def slack (L : ℕ) : ℚ := (fund L+1)*L

theorem fund_ge (L : ℕ) : 1 ≤ fund L := by unfold fund; exact le_add_of_nonneg_left (by positivity)
theorem slack_ge (L : ℕ) : 0 ≤ slack L := by
  have := fund_ge L; unfold slack; positivity

theorem value_ge (h : t ≤ b) : 0 ≤ value L b t := by
  have ht : (t:ℚ) ≤ b := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right (fund_ge L) (Nat.cast_nonneg (α := ℚ) b)
  unfold value beta; linarith

theorem fund_pos (L : ℕ) : 0 ≤ fund L := by linarith [fund_ge L]

inductive Book (L : ℕ) : ℕ → List Col → ℚ → Prop where
  | nil : Book L 0 [] 0
  | push {l o : List Col} {b t N : ℕ} {v : ℚ} (hl : l.length ≤ L) (hp : Paint l b t) (h : Book L N o v) :
    Book L (N+1) (l++o) (value L b t+v)

theorem Book.cost (h : Book L N l u) : 0 ≤ u ∧ u ≤ fund L*l.length := by
  induction h with
  | nil => simp
  | @push l o b t N v hl hp h ih =>
    obtain ⟨hb,he⟩ := paint_size hp
    refine ⟨add_nonneg (value_ge hb) ih.1,?_⟩
    have := mul_le_mul_of_nonneg_left (show (b:ℚ) ≤ l.length by exact_mod_cast show b ≤ l.length by omega)
      (fund_pos L)
    simp only [List.length_append,Nat.cast_add,value,beta]; linarith [ih.2]

theorem raw (l : List Col) : Paint l l.length 0 := by
  induction l with
  | nil => exact .nil
  | cons z _ h => exact .single _ h

theorem initial_book (l : List Col) (hL : 0 < L) :
    ∃ N u, Book L N l u ∧ N*L ≤ l.length+L := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    subst n
    by_cases h : l.length ≤ L
    · exact ⟨1,_,by simpa only [List.append_nil] using Book.push h (raw l) (Book.nil (L := L)),by simp⟩
    obtain ⟨N,v,hv,hN⟩ := ih (l.drop L).length (by simp; omega) (l.drop L) rfl
    have hl := Book.push (show (l.take L).length ≤ L by simp) (raw _) hv
    rw [List.take_append_drop] at hl
    exact ⟨_,_,hl,by rw [Nat.add_mul,one_mul]; simp at hN; omega⟩

/-- Each ordered block comes with its own surcharge bound. -/
inductive Orders (f : Read) (B : Columns) (L : ℕ) : ℕ → ℕ → List Col → ℚ → Prop where
  | nil (i : ℕ) : Orders f B L i 0 [] 0
  | push {i N : ℕ} {l o : List Col} {b : ℕ} {u v : ℚ} (hl : l.length ≤ L) (hp : Closed f B i l b u)
      (h : Orders f B L (i+l.length) N o v) :
    Orders f B L i (N+1) (l++o) (fund L*b+u+v)

theorem block_nonneg (h : Closed f B i l b u) (hw : GoodRow W f) :
    0 ≤ fund L*b+u := by
  have := floor_price h hw
  have := mul_le_mul_of_nonneg_right (fund_ge L) (Nat.cast_nonneg (α := ℚ) b)
  unfold beta at *; linarith

theorem Orders.nonneg (h : Orders f B L i N l v) (hw : GoodRow W f) : 0 ≤ v := by
  induction h with
  | nil => exact le_rfl
  | push _ hp _ ih => exact add_nonneg (block_nonneg hp hw) ih

instance (f : Read) (s : Sum) : Decidable (ready f s) := by unfold ready; infer_instance

/-- Traverse the blocks from the right. Only the block in which the phase
first becomes nonzero can require the exceptional allowance. -/
theorem Orders.run (h : Orders f B L i N l v) (hw : GoodRow W f) (hl : Held W l)
    (hs : s.H ∈ W) :
    ∃ r o n u, r.H ∈ W ∧ (ready f s → ready f r) ∧ Held (reduce W f) o ∧
      Joint f B i l r s o n ∧ Book L N o u ∧
      (n:ℚ)+u ≤ v + if ready f r then (if ready f s then 0 else slack L) else 0 := by
  classical
  induction h with
  | nil => exact ⟨s,[],0,0,hs,id,by simp [Held],Joint.nil ..,.nil,by split <;> simp_all⟩
  | @push i N l o b u v he hp h ih =>
    rw [held_append] at hl
    obtain ⟨t,z,m,w,ht,ht',hz,hj,hb,hm⟩ := ih hl.2
    by_cases hg : ready f t ∨ ∀ z ∈ l, f z = 0
    · obtain ⟨r,y,n,a,hr,hr',hy,hj',ha,hn⟩ := planned hp hl.1 hw ht hg
      have hh : y.length = l.length := hj'.length
      refine ⟨r,_,_,_,hr,hr' ∘ ht',held_append.mpr ⟨hy,hz⟩,hj'.append hj,
        .push (hh.le.trans he) ha hb,?_⟩
      simp only [Nat.cast_add,value]
      have := slack_ge L
      split_ifs at hm ⊢ <;> first | solve_by_elim | linarith
    push Not at hg
    obtain ⟨r,y,n,hr,hr',hy,hj',ha,hn⟩ := simple_block B i hl.1 hw ht
    have hfr := hr' (.inr hg.2)
    refine ⟨r,_,_,_,hr,fun _ => hfr,held_append.mpr ⟨hy,hz⟩,hj'.append hj,
      .push (ha.le.trans he) (raw y) hb,?_⟩
    rw [ite_eq_left hfr,ite_eq_right (mt ht' hg.1),Nat.cast_add]
    rw [ite_eq_right hg.1] at hm
    have h₁ : (n:ℚ) ≤ L := by exact_mod_cast hn.trans he
    have h₂ : (y.length:ℚ) ≤ L := by exact_mod_cast ha.le.trans he
    unfold value slack; push_cast
    linarith [mul_le_mul_of_nonneg_left h₂ (fund_pos L),block_nonneg (L := L) hp hw]

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
