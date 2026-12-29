module

public import FoldedSix
public import ExactDiameters.Common.Columns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Arithmetic for size six over residue rings

The three groups of coordinates are the central four-by-four block,
the outer row up to its corner, and the final column. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

open Fin.CommRing

set_option autoImplicit false

abbrev G (q : ℕ) := Unitriangular 5 (q+1)

variable {q : ℕ}

def pack (g : G q) : E q :=
  ⟨matrix g 0 1, matrix g 0 2, matrix g 1 2, matrix g 0 3, matrix g 1 3,
   matrix g 2 3, matrix g 0 4, matrix g 1 4, matrix g 2 4, matrix g 3 4,
   matrix g 0 5, matrix g 1 5, matrix g 2 5, matrix g 3 5, matrix g 4 5⟩

noncomputable def decode (b : E q) : G q :=
  ofUpper fun i j => match i.val, j.val with
    | 0, 1 => b.a01
    | 0, 2 => b.a02
    | 1, 2 => b.a12
    | 0, 3 => b.a03
    | 1, 3 => b.a13
    | 2, 3 => b.a23
    | 0, 4 => b.a04
    | 1, 4 => b.a14
    | 2, 4 => b.a24
    | 3, 4 => b.a34
    | 0, 5 => b.a05
    | 1, 5 => b.a15
    | 2, 5 => b.a25
    | 3, 5 => b.a35
    | 4, 5 => b.a45
    | _, _ => 0

@[simp] theorem pack_decode (b : E q) : pack (decode b) = b := by rfl

@[simp] theorem decode_pack (g : G q) : decode (pack g) = g := by
  apply ext_upper
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : ¬ _) h).elim

theorem pack_injective : Function.Injective (pack (q := q)) :=
  Function.LeftInverse.injective decode_pack

theorem pack_one : pack (1 : G q) = zero := by rfl

theorem decode_zero : decode (q := q) zero = 1 := by rw [← pack_one, decode_pack]

@[simp] theorem head_push (x : R q) (y : ℕ) : head (q := q) (pushDigit x y) = x := by
  apply Fin.ext
  simp [head, pushDigit]
  omega

@[simp] theorem drop_push (x : R q) (y : ℕ) : dropDigit q (pushDigit x y) = y := by
  simp [dropDigit, pushDigit, Nat.add_mul_div_left]
  omega

theorem push_inj {x u : R q} {y v : ℕ} :
    pushDigit x y = pushDigit u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (head (q := q)) h,by simpa using congrArg (dropDigit q) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem push_lt {n y : ℕ} (x : R q) (hy : y < (q+1)^n) :
    pushDigit x y < (q+1)^(n+1) := by
  rw [pushDigit, pow_succ', ← add_zero ((q+1)*_)]
  have he := Nat.mul_le_mul_left (q+1) hy
  rw [Nat.mul_succ] at he
  omega

theorem row_lt (b : E q) : row b < width q := by
  unfold row width
  repeat' apply push_lt
  simp

theorem col_lt (b : E q) : col b < count q := by
  unfold col count
  repeat' apply push_lt
  simp

theorem suffix_lt (b : E q) : suffix b < width q := by
  unfold suffix width
  repeat' apply push_lt
  simp

theorem block_lt (b : E q) : block b < blocks q := by
  unfold block blocks
  repeat' apply push_lt
  simp

theorem read_key (k : ℕ) : read q k = pack (ofKey 5 (q+1) k) := by
  rfl

theorem col_eq {g h : G q} : col (pack g) = col (pack h) ↔ lastColumn g = lastColumn h := by
  simp only [col, push_inj, and_true]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro e
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3, congrFun e 4⟩

theorem zero_col {b : E q} (h : col b = 0) :
    b.a05 = 0 ∧ b.a15 = 0 ∧ b.a25 = 0 ∧ b.a35 = 0 ∧ b.a45 = 0 := by
  change col b = col (zero : E q) at h
  simpa only [col, push_inj, and_true, zero] using h

@[simp] theorem col_join (q i j : ℕ) : col (join q i j) = 0 := by
  simp [join,col,pushDigit,zero]

theorem join_eta {b : E q} (h : col b = 0) : join q (block b) (row b) = b := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col h
  simp only [join, block, row, head_push, drop_push, zero]
  cases b
  simp_all

theorem decode_mirror (b : E q) : matrix (decode (mirror b)) = reflect (matrix (decode b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 3000000 in
theorem pack_mul (g h : G q) : pack (g*h) = mul (pack g) (pack h) := by
  have he (i j : Fin 6) : matrix (g*h) i j = (matrix g * matrix h) i j := rfl
  simp only [pack, he, Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, mul]
  simp +decide [matrix_diagonal, matrix_of_lt]
  have rot1 (a z : ZMod (q+1)) :
      a + z = z + a := by ring
  have rot2 (a b z : ZMod (q+1)) :
      a + (b + z) = z + a + b := by ring
  have rot3 (a b c z : ZMod (q+1)) :
      a + (b + (c + z)) = z + a + b + c := by ring
  have rot4 (a b c d z : ZMod (q+1)) :
      a + (b + (c + (d + z))) = z + a + b + c + d := by ring
  have rot5 (a b c d e z : ZMod (q+1)) :
      a + (b + (c + (d + (e + z)))) = z + a + b + c + d + e := by ring
  congr 1 <;> first | exact rot1 _ _ | exact rot2 _ _ _ | exact rot3 _ _ _ _ |
    exact rot4 _ _ _ _ _ | exact rot5 _ _ _ _ _ _

theorem decode_mul (b c : E q) : decode (mul b c) = decode b * decode c := by
  apply pack_injective
  simp [pack_mul]

set_option maxHeartbeats 1500000 in
theorem decode_inv (b : E q) : decode (inv b) = (decode b)⁻¹ := by
  have h : mul b (inv b) = zero := by
    simp only [mul, inv, zero, E.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← decode_mul, h, decode_zero]

def unit (n : Bool) : ℤˣ := if n then -1 else 1

set_option maxHeartbeats 1500000 in
theorem decode_move (b : E q) (i : Color) (n : Bool) :
    decode (move b (i,n)) = FixedModulus.Binary.X i (unit n : ℤ) * decode b := by
  apply pack_injective
  rw [pack_decode]
  conv => lhs; arg 1; rw [← pack_decode b]
  fin_cases i <;> simp only [pack, row_update] <;>
    simp +decide [matrix_diagonal, move, left] <;> cases n <;> rfl

end UnitriangularModularDiameter.Exact.FoldedSix
