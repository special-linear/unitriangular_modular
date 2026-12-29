module

public import ExactDiameters.Frames.Models.FrameNineCoord
public import ExactDiameters.Frames.Models.FrameModel
meta import ExactDiameters.Frames.Models.FrameNineCoord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # A matrix model for the row and block tests in size 9 -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeNine

set_option autoImplicit false

open Fin.CommRing

set_option maxHeartbeats 2600000

variable {q : ℕ}

def eps (k : ℕ) (i : Fin 9) : ℤˣ :=
  if i = 8 then 1 else unit (k.testBit i.val)

def colors (k : ℕ) (i : Fin 8) : ℤˣ :=
  eps k i.castSucc * eps k i.succ

private theorem telescopes : ∀ (k : Fin 256) (i j : Fin 9) (h : i < j),
    Root.signMultiplier (⟨(i,j),h⟩ : Root 8) (colors k.val) = eps k.val i * eps k.val j := by
  native_decide

private theorem factor (k : ℕ) (i : Fin 9) (hi : i ≠ 8) :
    ((eps k i : ℤ) : ZMod (q+1)) = sign (k.testBit i.val) := by
  rw [eps, ite_eq_right hi]
  cases k.testBit i.val <;> rfl

private theorem flip_entry (k : ℕ) (b : E q) (i j : Fin 9) (h : i < j) :
    matrix (decode (flip k b)) i j =
      ((eps k i : ℤ) : ZMod (q+1)) * matrix (decode b) i j * ((eps k j : ℤ) : ZMod (q+1)) := by
  rw [factor k i (by intro hi; subst i; exact (Fin.le_last j).not_gt h)]
  by_cases hj : j = 8
  · subst j
    rw [show eps k 8 = 1 by rfl, Units.val_one, Int.cast_one, mul_one]
    fin_cases i <;> first | rfl | exact ((by decide : ¬ _) h).elim
  rw [factor k j hj]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact ((by decide : ¬ _) h).elim | exact (hj rfl).elim

theorem matrix_flip (k : ℕ) (hk : k < 256) (b : E q) :
    matrix (decode (flip k b)) = signDiagonal (q+1) (colors k) *
      matrix (decode b) * signDiagonal (q+1) (colors k) := by
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := q+1) (colors k)
  rw [← hφ]
  congr 1
  apply ext_upper
  intro i j h
  rw [hφ, flip_entry k b i j h]
  let r : Root 8 := ⟨(i,j),h⟩
  have he := signDiagonal_entry (m := q+1) (colors k) (matrix (decode b)) r
  change _ = _ * matrix (decode b) i j at he
  rw [he, show r.signMultiplier (colors k) = _ from telescopes ⟨k,hk⟩ i j h,
    Units.val_mul, Int.cast_mul]
  ring


theorem flip_blocks (s : ℕ) (hs : s < innerSigns 7) (b : E q) :
    block (flip (2*s) b) = orientBlock (ops q) (block b) s ∧
    block (flip (2*s+1) b) = orientBlock (ops q) (block b) s := by
  have he : ∀ t : Fin 64, block (flip (2*t.val+1) b) = block (flip (2*t.val) b) := by
    intro t; fin_cases t <;> rfl
  rw [show block (flip (2*s+1) b) = block (flip (2*s) b) from he ⟨s,hs⟩]
  simp only [orientBlock, ops, block, flip, join, head_push, drop_push, and_self]

theorem split_column {b : E q} (h : col b = 0) (u : E q) :
    col (mul b u) = col (mul (join q 0 (row b)) u) % (q+1) +
      (q+1) * (col (mul (join q (block b) 0) u) / (q+1)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col h
  have hp (x : R q) (y : ℕ) : pushDigit x y % (q+1) = x.val :=
    congrArg Fin.val (head_push x y)
  have hd (x : R q) (y : ℕ) : pushDigit x y / (q+1) = y := drop_push x y
  simp only [col,mul,block,row,join,head_push,drop_push,zero,h0,h1,h2,h3,h4,h5,h6,h7,hp,hd]
  rfl

noncomputable def model (q : ℕ) : Model (ops q) where
  pack := pack
  decode := decode
  encode := pack_decode
  restore := decode_pack
  pack_one := pack_one
  zero_col := by simp [ops,zero,col,pushDigit]
  col_eq := col_eq
  product := decode_mul
  reflection := decode_mirror
  inverse := decode_inv
  unit := unit
  action := decode_move
  read_key := read_key
  colors := colors
  conjugate := matrix_flip
  positive := by decide
  sign_bound := by intro s hs; change s < 64 at hs; change _ < 256; omega
  col_lt := col_lt
  row_lt := row_lt
  top_lt := top_lt
  block_lt := block_lt
  col_join := col_join q
  join_eta := join_eta
  join_zero := by simp [ops,join,zero,head,dropDigit]
  inv_zero := by
    intro b hb
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col hb
    simp [ops,col,inv,pushDigit,h0,h1,h2,h3,h4,h5,h6,h7]
  mul_zero := by
    intro b u hb hu
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col hb
    obtain ⟨uh0,uh1,uh2,uh3,uh4,uh5,uh6,uh7⟩ := zero_col hu
    simp [ops,col,mul,pushDigit,h0,h1,h2,h3,h4,h5,h6,h7,uh0,uh1,uh2,uh3,uh4,uh5,uh6,uh7]
  flip_zero := by
    intro s b hb
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col hb
    simp [ops,col,pushDigit,flip,h0,h1,h2,h3,h4,h5,h6,h7]
  flip_col := by intros; simp only [ops,col,flip,column,head_push,drop_push]
  flip_row := by intros; simp only [ops,row,flip,join,head_push,drop_push]
  flip_block := flip_blocks
  step_zero := by
    intro h r i hi n
    fin_cases i <;> first | exact ((by decide : ¬ _) hi).elim |
      simp [ops,col,pushDigit,move,left,join,zero]
  first_block := by intros; rfl
  first_row := by
    intros
    simp only [ops,move,left,withRow,first,top,join,row,head_push,drop_push]
  step_block := by
    rintro h r ⟨i,n⟩ hi
    fin_cases i <;> rfl
  step_row := by
    rintro h b ⟨i,n⟩ hi
    fin_cases i
    · exact (Nat.lt_irrefl 0 hi).elim
    all_goals simp only [ops,row,move,left,join,head_push,drop_push]
  row_mul := by intros; simp only [ops,row,mul,join,head_push,drop_push]
  block_mul := by intros; simp only [ops,block,mul,join,head_push,drop_push]
  inverse_row := by
    intro b hb u
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := zero_col hb
    simp only [ops,col,mirror,mul,row,join,zero,head_push,drop_push,h0,h1,h2,h3,h4,h5,h6,h7]
  split_end := split_column

end UnitriangularModularDiameter.Exact.Frames.SizeNine
