module

public import ExactDiameters.Six.Chart.FoldedCoordinates
public import ExactDiameters.Common.ColumnLift
meta import ExactDiameters.Six.Chart.FoldedCoordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Sign changes and the size-five chart -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

variable {q : ℕ}

noncomputable def len (b : E q) := wordLength (decode b)

theorem len_mirror (b : E q) : len (mirror b) = len b := length_reflect (decode_mirror b)

theorem len_inv (b : E q) : len (inv b) = len b := by
  rw [len, decode_inv, length_inv]; rfl

def eps (k : ℕ) (i : Fin 6) : ℤˣ :=
  if i = 5 then 1 else unit (k.testBit i.val)

def colors (k : ℕ) (i : Fin 5) : ℤˣ :=
  eps k i.castSucc * eps k i.succ

private theorem telescopes : ∀ (k : Fin 32) (i j : Fin 6) (h : i < j),
    Root.signMultiplier (⟨(i,j),h⟩ : Root 5) (colors k.val) = eps k.val i * eps k.val j := by
  native_decide

private theorem factor (k : ℕ) (i : Fin 6) (hi : i ≠ 5) :
    ((eps k i : ℤ) : ZMod (q+1)) = sign (k.testBit i.val) := by
  rw [eps, ite_eq_right hi]
  cases k.testBit i.val <;> rfl

private theorem flip_entry (k : ℕ) (b : E q) (i j : Fin 6) (h : i < j) :
    matrix (decode (flip k b)) i j =
      ((eps k i : ℤ) : ZMod (q+1)) * matrix (decode b) i j * ((eps k j : ℤ) : ZMod (q+1)) := by
  rw [factor k i (by intro hi; subst i; exact (Fin.le_last j).not_gt h)]
  by_cases hj : j = 5
  · subst j
    rw [show eps k 5 = 1 by rfl, Units.val_one, Int.cast_one, mul_one]
    fin_cases i <;> first | rfl | exact ((by decide : ¬ _) h).elim
  rw [factor k j hj]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact ((by decide : ¬ _) h).elim | exact (hj rfl).elim

theorem matrix_flip (k : ℕ) (hk : k < 32) (b : E q) :
    matrix (decode (flip k b)) = signDiagonal (q+1) (colors k) *
      matrix (decode b) * signDiagonal (q+1) (colors k) := by
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := q+1) (colors k)
  rw [← hφ]
  congr 1
  apply ext_upper
  intro i j h
  rw [hφ, flip_entry k b i j h]
  let r : Root 5 := ⟨(i,j),h⟩
  have he := signDiagonal_entry (m := q+1) (colors k) (matrix (decode b)) r
  change _ = _ * matrix (decode b) i j at he
  rw [he, show r.signMultiplier (colors k) = _ from telescopes ⟨k,hk⟩ i j h,
    Units.val_mul, Int.cast_mul]
  ring

theorem len_flip (k : ℕ) (hk : k < 32) (b : E q) : len (flip k b) = len b :=
  length_signs _ (matrix_flip k hk b)

theorem every_spec {f : ℕ → Bool} {n : ℕ} (h : every f n = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with he | hl
    · exact he.symm ▸ h.1
    exact ih h.2 k hl

noncomputable def model (q : ℕ) : ColumnLift.Encoding 5 (q+1) (E q) where
  pack := pack
  decode := decode
  encode := pack_decode
  restore := decode_pack
  col := col
  col_one := by rw [pack_one]; simp [col, zero, pushDigit]
  col_eq := col_eq
  mul := mul
  product := decode_mul
  mirror := mirror
  reflection := decode_mirror
  inv := inv
  inverse := decode_inv
  move := move
  unit := unit
  action := decode_move

theorem run_le (q : ℕ) (w : Path) : len (run q w) ≤ w.length := (model q).path_le w


theorem parallel_spec {f : ℕ → Bool} {s n d : ℕ} (h : parallel f s n d = true)
    (i : ℕ) (lo : s ≤ i) (hi : i < s+n) : f i = true := by
  induction d generalizing s n with
  | zero =>
    rw [parallel] at h
    simpa only [Nat.add_sub_of_le lo] using every_spec h (i-s) (by omega)
  | succ d ih =>
    rw [parallel, Bool.and_eq_true] at h
    by_cases hlt : i < s + n / 2
    · exact ih h.2 lo hlt
    · exact ih h.1 (by omega) (by omega)

variable {c : Chart}

theorem flip_zero (s : ℕ) {b : E q} (h : col b = 0) : col (flip s b) = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col h
  simp [col, pushDigit, flip, h0,h1,h2,h3,h4]

theorem reduce_chart (h : chartOK q c = true) (b : E q) (hb : col b = 0) :
    let a := address c (block b)
    let j := rank c a.mask (row b)
    a.id < c.reps.size ∧ j < c.rows.size ∧
    len (join q c.reps[a.id]! c.rows[j]!) = len b := by
  let a := address c (block b)
  let j := rank c a.mask (row b)
  rw [chartOK, Bool.and_eq_true] at h
  have hp := every_spec h.1 _ (block_lt b)
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  have hs : a.mask < 8 := hp.1.2
  have hr := every_spec (every_spec h.2 _ hs) _ (row_lt b)
  simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  refine ⟨hp.1.1,hr.1,?_⟩
  have eq (s : ℕ) (hs : s < 32)
      (hm : block (flip s b) = orientBlock q (block b) a.mask)
      (he : row (flip s (join q 0 (row b))) = c.rows[j]!) :
      len (join q c.reps[a.id]! c.rows[j]!) = len b := by
    have hr' : row (flip s b) = c.rows[j]! := by
      simpa only [row,flip,join,head_push,drop_push] using he
    have hm' : block (flip s b) = c.reps[a.id]! := hm.trans hp.2
    rw [← hm', ← hr', join_eta (flip_zero s hb), len_flip _ hs]
  rcases hr.2 with he|he
  · apply eq (2*a.mask) (by omega) _ he
    simp only [orientBlock, block, join, flip, head_push, drop_push]
  · apply eq (2*a.mask+1) (by omega) _ he
    have e : ∀ s : Fin 8, block (flip (2*s.val+1) b) = block (flip (2*s.val) b) := by
      intro s; fin_cases s <;> rfl
    rw [show block (flip (2*a.mask+1) b) = _ from e ⟨_,hs⟩]
    simp only [orientBlock, block, join, flip, head_push, drop_push]

end UnitriangularModularDiameter.Exact.FoldedSix
