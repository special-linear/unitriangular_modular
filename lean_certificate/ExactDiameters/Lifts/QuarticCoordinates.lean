module

public import QuarticBall
public import ExactDiameters.Common.Columns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Arithmetic for size seven modulo four

The twenty-one entries are in increasing column order. The first fifteen digits
encode the leading block independently of the final column. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.QuarticBall

open Fin.CommRing

set_option autoImplicit false

abbrev G := Unitriangular 6 4

def pack (g : G) : E :=
  ⟨matrix g 0 1, matrix g 0 2, matrix g 1 2, matrix g 0 3, matrix g 1 3,
   matrix g 2 3, matrix g 0 4, matrix g 1 4, matrix g 2 4, matrix g 3 4,
   matrix g 0 5, matrix g 1 5, matrix g 2 5, matrix g 3 5, matrix g 4 5,
   matrix g 0 6, matrix g 1 6, matrix g 2 6, matrix g 3 6, matrix g 4 6,
   matrix g 5 6⟩

noncomputable def decode (b : E) : G :=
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
    | _, _ => 0

@[simp] theorem pack_decode (b : E) : pack (decode b) = b := by rfl

@[simp] theorem decode_pack (g : G) : decode (pack g) = g := by
  apply ext_upper
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : ¬ _) h).elim

theorem pack_injective : Function.Injective pack :=
  Function.LeftInverse.injective decode_pack

theorem pack_one : pack 1 = zero := by rfl

theorem decode_zero : decode zero = 1 := by rw [← pack_one, decode_pack]

theorem base_lt (b : E) : base b < size := by
  unfold base size
  omega

theorem col_lt (b : E) : col b < count := by
  unfold col count
  omega

set_option maxHeartbeats 5000000 in
theorem read_base {b : E} (h : col b = 0) : read (base b) = b := by
  cases b
  simp only [col] at h
  simp only [read, base, digit, E.mk.injEq, Fin.ext_iff]
  repeat' apply And.intro
  all_goals omega

theorem base_read {k : ℕ} (h : k < size) : base (read k) = k := by
  unfold size at h
  simp only [base, read, digit]
  omega

theorem col_read {k : ℕ} (h : k < size) : col (read k) = 0 := by
  unfold size at h
  simp only [col, read, digit]
  omega

theorem read_key (k : ℕ) : read k = pack (ofKey 6 4 k) := by
  rfl

theorem col_eq {g h : G} : col (pack g) = col (pack h) ↔ lastColumn g = lastColumn h := by
  constructor
  · intro he
    have eq (b c : E) (hh : col b = col c) :
        b.a06 = c.a06 ∧ b.a16 = c.a16 ∧ b.a26 = c.a26 ∧ b.a36 = c.a36 ∧
        b.a46 = c.a46 ∧ b.a56 = c.a56 := by
      have extract (x : E) :
          (digit (col x) 1, digit (col x) 4, digit (col x) 16, digit (col x) 64,
            digit (col x) 256, digit (col x) 1024) =
            (x.a06, x.a16, x.a26, x.a36, x.a46, x.a56) := by
        simp only [digit, col, Prod.mk.injEq, Fin.ext_iff]
        repeat' apply And.intro
        all_goals omega
      have hb := extract b
      rw [hh, extract] at hb
      simpa only [Prod.mk.injEq] using hb.symm
    obtain ⟨e0,e1,e2,e3,e4,e5⟩ := eq _ _ he
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  · intro he
    change (lastColumn g 0).val + 4*(lastColumn g 1).val + 16*(lastColumn g 2).val +
      64*(lastColumn g 3).val + 256*(lastColumn g 4).val + 1024*(lastColumn g 5).val = _
    rw [he]
    rfl

theorem decode_mirror (b : E) : matrix (decode (mirror b)) = reflect (matrix (decode b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 5000000 in
theorem pack_mul (g h : G) : pack (g*h) = mul (pack g) (pack h) := by
  have he (i j : Fin 7) : matrix (g*h) i j = (matrix g * matrix h) i j := rfl
  simp only [pack, he, Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, mul]
  simp +decide [matrix_diagonal, matrix_of_lt]
  have rot1 (a z : ZMod 4) :
      a + z = z + a := by ring
  have rot2 (a b z : ZMod 4) :
      a + (b + z) = z + a + b := by ring
  have rot3 (a b c z : ZMod 4) :
      a + (b + (c + z)) = z + a + b + c := by ring
  have rot4 (a b c d z : ZMod 4) :
      a + (b + (c + (d + z))) = z + a + b + c + d := by ring
  have rot5 (a b c d e z : ZMod 4) :
      a + (b + (c + (d + (e + z)))) = z + a + b + c + d + e := by ring
  have rot6 (a b c d e f z : ZMod 4) :
      a + (b + (c + (d + (e + (f + z))))) = z + a + b + c + d + e + f := by ring
  congr 1 <;> first | exact rot1 _ _ | exact rot2 _ _ _ | exact rot3 _ _ _ _ |
    exact rot4 _ _ _ _ _ | exact rot5 _ _ _ _ _ _ | exact rot6 _ _ _ _ _ _ _

theorem decode_mul (b c : E) : decode (mul b c) = decode b * decode c := by
  apply pack_injective
  simp [pack_mul]

set_option maxHeartbeats 5000000 in
theorem decode_inv (b : E) : decode (inv b) = (decode b)⁻¹ := by
  have h : mul b (inv b) = zero := by
    simp only [mul, inv, zero, E.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← decode_mul, h, decode_zero]

def unit (n : Bool) : ℤˣ := if n then -1 else 1

set_option maxHeartbeats 5000000 in
theorem decode_move (b : E) (i : Color) (n : Bool) :
    decode (move b (i,n)) = FixedModulus.Binary.X i (unit n : ℤ) * decode b := by
  apply pack_injective
  rw [pack_decode]
  conv => lhs; arg 1; rw [← pack_decode b]
  fin_cases i <;> simp only [pack, row_update] <;>
    simp +decide [matrix_diagonal, move, left] <;> cases n <;> rfl

end UnitriangularModularDiameter.Exact.QuarticBall
