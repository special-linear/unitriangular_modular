module

public import FixedModulusAsymptotics.Lower.Discretization.IntegerMatrix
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

namespace Raw

set_option maxHeartbeats 600000


abbrev Table := Array ℕ

/-- Decimal stream. The decoder and indexing are untrusted witness choices. -/
def parse (s : String) : Table :=
  ((s.push ' ').foldl (fun (t : Table × ℕ × Bool) c =>
    if c.isDigit then (t.1,10*t.2.1 + (c.toNat-48),true)
    else if t.2.2 then (t.1.push t.2.1,0,false) else t) (#[],0,false)).1

def index : Row → ℕ
  | [] => 0
  | x::l => (l.countP (· < x)) * l.length.factorial + index l

def offset : ℕ → ℕ
  | 0 => 0
  | n+1 => n.factorial + offset n

def entry (w : Table) (i : ℕ) (l : Row) : ℤ :=
  (w[2*(offset l.length - 1 + index l) + i]?.getD 0 : ℕ)

namespace Input

variable (b : Input)

def row (w : Table) (B : ℚ) (l : Row) : Bool :=
  let a := entry w 0
  let v := entry w 1
  let u := b.matrix a l
  let H : ℤ := 100000^l.length
  decide (0 < a l ∧ 0 < u ∧ H*a l ≤ b.transpose v l ∧
    ((H*v l : ℤ) : ℚ) ≤ B^2 * u)

def seed (w : Table) (n : ℕ) (B : ℚ) :=
  (List.range n).permutations.all (b.row w B)

theorem row_spec (h : b.good) {w : Table} {B : ℚ} {l : Row} (hr : b.row w B l = true) :
    let a : V := fun k => entry w 0 k
    let v : V := fun k => entry w 1 k
    let p := b.data h
    0 < a l ∧ 0 < J p l.length a l ∧ a l ≤ Jt p l.length v l ∧
      v l ≤ (B:ℝ)^2 * J p l.length a l := by
  simp only [row,decide_eq_true_eq] at hr
  obtain ⟨ha,hb,hc,hd⟩ := hr
  let H : ℝ := 100000^l.length
  have hh : 0 < H := by unfold H; positivity
  have he : 0 < (b.matrix (entry w 0) l : ℝ) := by exact_mod_cast hb
  have ht : H * (entry w 0 l : ℝ) ≤ (b.transpose (entry w 1) l : ℝ) := by
    unfold H; exact_mod_cast hc
  have hu : H * (entry w 1 l : ℝ) ≤ (B:ℝ)^2 * (b.matrix (entry w 0) l : ℝ) := by
    have hu' := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at hu'
    exact hu'
  rw [b.matrix_spec h] at he hu
  rw [b.transpose_spec h] at ht
  refine ⟨by simpa only using (Int.cast_pos (R := ℝ)).mpr ha,(pos_of_mul_pos_right he hh.le),
    (mul_le_mul_iff_right₀ hh).mp ht,?_⟩
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [mul_left_comm] at hu
  exact hu

theorem seed_spec (h : b.good) {w : Table} {n : ℕ} {B : ℚ} (hB : 0 ≤ (B:ℝ))
    (hr : b.seed w n B = true) : Bound n (T (b.data h) n) B := by
  apply initial_bound _ hB (fun k => entry w 0 k) (fun k => entry w 1 k)
  intro k hk
  have hh := b.row_spec h (List.all_eq_true.mp hr k (List.mem_permutations.mpr hk))
  simp only [hk.length_eq,List.length_range] at hh
  exact hh

end Input

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
