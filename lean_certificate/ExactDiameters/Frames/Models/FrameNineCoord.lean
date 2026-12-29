module

public import FrameNine
public import ExactDiameters.Common.Columns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Arithmetic in size 9 over residue rings -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

open Fin.CommRing

set_option maxHeartbeats 1300000

set_option autoImplicit false

abbrev G (q : ℕ) := Unitriangular 8 (q+1)

variable {q : ℕ}

def pack (g : G q) : E q :=
  ⟨matrix g 0 1,
   matrix g 0 2,
   matrix g 1 2,
   matrix g 0 3,
   matrix g 1 3,
   matrix g 2 3,
   matrix g 0 4,
   matrix g 1 4,
   matrix g 2 4,
   matrix g 3 4,
   matrix g 0 5,
   matrix g 1 5,
   matrix g 2 5,
   matrix g 3 5,
   matrix g 4 5,
   matrix g 0 6,
   matrix g 1 6,
   matrix g 2 6,
   matrix g 3 6,
   matrix g 4 6,
   matrix g 5 6,
   matrix g 0 7,
   matrix g 1 7,
   matrix g 2 7,
   matrix g 3 7,
   matrix g 4 7,
   matrix g 5 7,
   matrix g 6 7,
   matrix g 0 8,
   matrix g 1 8,
   matrix g 2 8,
   matrix g 3 8,
   matrix g 4 8,
   matrix g 5 8,
   matrix g 6 8,
   matrix g 7 8⟩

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
    | 0, 6 => b.a06
    | 1, 6 => b.a16
    | 2, 6 => b.a26
    | 3, 6 => b.a36
    | 4, 6 => b.a46
    | 5, 6 => b.a56
    | 0, 7 => b.a07
    | 1, 7 => b.a17
    | 2, 7 => b.a27
    | 3, 7 => b.a37
    | 4, 7 => b.a47
    | 5, 7 => b.a57
    | 6, 7 => b.a67
    | 0, 8 => b.a08
    | 1, 8 => b.a18
    | 2, 8 => b.a28
    | 3, 8 => b.a38
    | 4, 8 => b.a48
    | 5, 8 => b.a58
    | 6, 8 => b.a68
    | 7, 8 => b.a78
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

theorem row_lt (b : E q) : row b < width 7 q := by
  unfold row width
  repeat' apply push_lt
  simp

theorem col_lt (b : E q) : col b < count 7 q := by
  unfold col count
  repeat' apply push_lt
  simp

theorem top_lt (b : E q) : top b < tops 7 q := by
  unfold top tops
  repeat' apply push_lt
  simp

theorem block_lt (b : E q) : block b < blocks 7 q := by
  unfold block blocks
  repeat' apply push_lt
  simp

theorem read_key (k : ℕ) : read q k = pack (ofKey 8 (q+1) k) := by
  rfl

theorem col_eq {g h : G q} : col (pack g) = col (pack h) ↔ lastColumn g = lastColumn h := by
  simp only [col, push_inj, and_true]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  · intro e
    exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3, congrFun e 4, congrFun e 5, congrFun e 6, congrFun e 7⟩

theorem zero_col {b : E q} (h : col b = 0) :
    b.a08 = 0 ∧ b.a18 = 0 ∧ b.a28 = 0 ∧ b.a38 = 0 ∧ b.a48 = 0 ∧ b.a58 = 0 ∧ b.a68 = 0 ∧ b.a78 = 0 := by
  change col b = col (zero : E q) at h
  simpa only [col, push_inj, and_true, zero] using h

@[simp] theorem col_join (q i j : ℕ) : col (join q i j) = 0 := by
  simp [join,col,pushDigit,zero]

theorem join_eta {b : E q} (h : col b = 0) : join q (block b) (row b) = b := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col h
  simp only [join, block, row, head_push, drop_push, zero]
  cases b
  simp_all

theorem decode_mirror (b : E q) : matrix (decode (mirror b)) = reflect (matrix (decode b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 7000000 in
theorem pack_mul (g h : G q) : pack (g*h) = mul (pack g) (pack h) := by
  have he (i j : Fin 9) : matrix (g*h) i j = (matrix g * matrix h) i j := rfl
  simp only [pack, he, Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, mul]
  simp +decide [matrix_diagonal, matrix_of_lt]
  have rot1 (x0 z : ZMod (q+1)) :
      x0 + (z) = z + x0 := by ring
  have rot2 (x0 x1 z : ZMod (q+1)) :
      x0 + (x1 + (z)) = z + x0 + x1 := by ring
  have rot3 (x0 x1 x2 z : ZMod (q+1)) :
      x0 + (x1 + (x2 + (z))) = z + x0 + x1 + x2 := by ring
  have rot4 (x0 x1 x2 x3 z : ZMod (q+1)) :
      x0 + (x1 + (x2 + (x3 + (z)))) = z + x0 + x1 + x2 + x3 := by ring
  have rot5 (x0 x1 x2 x3 x4 z : ZMod (q+1)) :
      x0 + (x1 + (x2 + (x3 + (x4 + (z))))) = z + x0 + x1 + x2 + x3 + x4 := by ring
  have rot6 (x0 x1 x2 x3 x4 x5 z : ZMod (q+1)) :
      x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (z)))))) = z + x0 + x1 + x2 + x3 + x4 + x5 := by ring
  have rot7 (x0 x1 x2 x3 x4 x5 x6 z : ZMod (q+1)) :
      x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (z))))))) = z + x0 + x1 + x2 + x3 + x4 + x5 + x6 := by ring
  have rot8 (x0 x1 x2 x3 x4 x5 x6 x7 z : ZMod (q+1)) :
      x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (z)))))))) = z + x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 := by ring
  congr 1 <;> first
    | exact rot1 _ _
    | exact rot2 _ _ _
    | exact rot3 _ _ _ _
    | exact rot4 _ _ _ _ _
    | exact rot5 _ _ _ _ _ _
    | exact rot6 _ _ _ _ _ _ _
    | exact rot7 _ _ _ _ _ _ _ _
    | exact rot8 _ _ _ _ _ _ _ _ _

theorem decode_mul (b c : E q) : decode (mul b c) = decode b * decode c := by
  apply pack_injective
  simp [pack_mul]

set_option maxHeartbeats 5000000 in
theorem decode_inv (b : E q) : decode (inv b) = (decode b)⁻¹ := by
  have undo1 (x0 : ZMod (q+1)) :
      x0 + (-x0) = 0 := by ring
  have undo2 (x0 x1 : ZMod (q+1)) :
      x0 + (-x0 - x1) + x1 = 0 := by ring
  have undo3 (x0 x1 x2 : ZMod (q+1)) :
      x0 + (-x0 - x1 - x2) + x1 + x2 = 0 := by ring
  have undo4 (x0 x1 x2 x3 : ZMod (q+1)) :
      x0 + (-x0 - x1 - x2 - x3) + x1 + x2 + x3 = 0 := by ring
  have undo5 (x0 x1 x2 x3 x4 : ZMod (q+1)) :
      x0 + (-x0 - x1 - x2 - x3 - x4) + x1 + x2 + x3 + x4 = 0 := by ring
  have undo6 (x0 x1 x2 x3 x4 x5 : ZMod (q+1)) :
      x0 + (-x0 - x1 - x2 - x3 - x4 - x5) + x1 + x2 + x3 + x4 + x5 = 0 := by ring
  have undo7 (x0 x1 x2 x3 x4 x5 x6 : ZMod (q+1)) :
      x0 + (-x0 - x1 - x2 - x3 - x4 - x5 - x6) + x1 + x2 + x3 + x4 + x5 + x6 = 0 := by ring
  have undo8 (x0 x1 x2 x3 x4 x5 x6 x7 : ZMod (q+1)) :
      x0 + (-x0 - x1 - x2 - x3 - x4 - x5 - x6 - x7) + x1 + x2 + x3 + x4 + x5 + x6 + x7 = 0 := by ring
  have h : mul b (inv b) = zero := by
    simp only [mul, inv, zero, E.mk.injEq]
    exact ⟨undo1 _,
      undo2 _ _,
      undo1 _,
      undo3 _ _ _,
      undo2 _ _,
      undo1 _,
      undo4 _ _ _ _,
      undo3 _ _ _,
      undo2 _ _,
      undo1 _,
      undo5 _ _ _ _ _,
      undo4 _ _ _ _,
      undo3 _ _ _,
      undo2 _ _,
      undo1 _,
      undo6 _ _ _ _ _ _,
      undo5 _ _ _ _ _,
      undo4 _ _ _ _,
      undo3 _ _ _,
      undo2 _ _,
      undo1 _,
      undo7 _ _ _ _ _ _ _,
      undo6 _ _ _ _ _ _,
      undo5 _ _ _ _ _,
      undo4 _ _ _ _,
      undo3 _ _ _,
      undo2 _ _,
      undo1 _,
      undo8 _ _ _ _ _ _ _ _,
      undo7 _ _ _ _ _ _ _,
      undo6 _ _ _ _ _ _,
      undo5 _ _ _ _ _,
      undo4 _ _ _ _,
      undo3 _ _ _,
      undo2 _ _,
      undo1 _⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← decode_mul, h, decode_zero]

def unit (n : Bool) : ℤˣ := if n then -1 else 1

set_option maxHeartbeats 5000000 in
theorem decode_move (b : E q) (i : Color) (n : Bool) :
    decode (move b (i,n)) = FixedModulus.Binary.X i (unit n : ℤ) * decode b := by
  apply pack_injective
  rw [pack_decode]
  conv => lhs; arg 1; rw [← pack_decode b]
  fin_cases i <;> simp only [pack, row_update] <;>
    simp +decide [matrix_diagonal, move, left] <;> cases n <;> rfl

end UnitriangularModularDiameter.Exact.Frames.SizeNine
