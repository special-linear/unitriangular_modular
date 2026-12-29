module

public import ExactDiameters.Lifts.ModEightCoordinates
meta import ExactDiameters.Lifts.ModEightCoordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Choosing a least-cost last column and handling exceptional lifts -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.ModEightBall

set_option autoImplicit false

noncomputable def len (b : E) := wordLength (decode b)

theorem len_mirror (b : E) : len (mirror b) = len b := length_reflect (decode_mirror b)

theorem len_inv (b : E) : len (inv b) = len b := by
  rw [len, decode_inv, length_inv]; rfl

private def eps (k : ℕ) (i : Fin 6) : ℤˣ :=
  if i = 5 then 1 else unit (k.testBit i.val)

private def colors (k : ℕ) (i : Fin 5) : ℤˣ :=
  eps k i.castSucc * eps k i.succ

private theorem telescopes : ∀ (k : Fin 32) (i j : Fin 6) (h : i < j),
    Root.signMultiplier (⟨(i,j),h⟩ : Root 5) (colors k.val) = eps k.val i * eps k.val j := by
  native_decide

private theorem factor (k : ℕ) (i : Fin 6) (hi : i ≠ 5) :
    ((eps k i : ℤ) : ZMod 8) = sign (k.testBit i.val) := by
  rw [eps, ite_eq_right hi]
  cases k.testBit i.val <;> rfl

private theorem flip_entry (k : ℕ) (b : E) (i j : Fin 6) (h : i < j) :
    matrix (decode (flip k b)) i j =
      ((eps k i : ℤ) : ZMod 8) * matrix (decode b) i j * ((eps k j : ℤ) : ZMod 8) := by
  rw [factor k i (by intro hi; subst i; exact (Fin.le_last j).not_gt h)]
  by_cases hj : j = 5
  · subst j
    rw [show eps k 5 = 1 by rfl, Units.val_one, Int.cast_one, mul_one]
    fin_cases i <;> first | rfl | exact ((by decide : ¬ _) h).elim
  rw [factor k j hj]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact ((by decide : ¬ _) h).elim | exact (hj rfl).elim

theorem len_flip (k : ℕ) (hk : k < 32) (b : E) : len (flip k b) = len b := by
  apply length_signs (colors k)
  obtain ⟨φ,hφ,_⟩ := sign_conjugation (m := 8) (colors k)
  rw [← hφ]
  congr 1
  apply ext_upper
  intro i j h
  rw [hφ, flip_entry k b i j h]
  let r : Root 5 := ⟨(i,j),h⟩
  have he := signDiagonal_entry (m := 8) (colors k) (matrix (decode b)) r
  change _ = _ * matrix (decode b) i j at he
  rw [he, show r.signMultiplier (colors k) = _ from telescopes ⟨k,hk⟩ i j h,
    Units.val_mul, Int.cast_mul]
  ring

private theorem can_flip :
    ∀ a b c d e : R, let g := {zero with a05 := a, a15 := b, a25 := c, a35 := d, a45 := e}
    ∃ k : Fin 32, col (flip k.val g) = normal (col g) := by native_decide

private theorem normal_twice : ∀ v : Fin 32768, normal (normal v.val) = normal v.val := by
  native_decide

theorem good_spec {v : ℕ} (h : good v = true) :
    col (get v).build = v ∧ (get v).first.length = (get (normal v)).first.length := by
  simpa only [good, Bool.and_eq_true, beq_iff_eq] using h

def price (b : E) := (get (col b)).first.length

def Least (b : E) : Prop := ∀ y, len y = len b → price b ≤ price y

/-- Among packed matrices of a fixed length, choose one minimizing the
cost of the first column lift. Transport its last column to nonnegative
least residues without changing this cost. -/
theorem choose_least (valid : ∀ k < count, good k = true) (b : E) :
    ∃ y, len y = len b ∧ Least y ∧ normal (col y) = col y := by
  classical
  have ex : ∃ t, ∃ y, len y = len b ∧ price y = t := ⟨_,b,rfl,rfl⟩
  obtain ⟨x,hx,hp⟩ := Nat.find_spec ex
  obtain ⟨k,hk⟩ := can_flip x.a05 x.a15 x.a25 x.a35 x.a45
  change col (flip k.val x) = normal (col x) at hk
  have he := (len_flip k.val k.isLt x).trans hx
  have hprice : price (flip k.val x) = price x := by
    unfold price
    rw [hk]
    exact (good_spec (valid _ (col_lt x))).2.symm
  refine ⟨_,he,?_,?_⟩
  · intro y hy
    rw [hprice,hp]
    exact Nat.find_min' ex ⟨y,hy.trans he,rfl⟩
  · rw [hk]
    exact normal_twice ⟨_, col_lt x⟩

theorem exceptional_sound {keys : List ℕ} (h : ShortProducts 5 8 28 keys)
    {b : E} (hb : exceptional keys b = true) : len b ≤ 28 := by
  obtain ⟨k,hk,ha⟩ := List.any_eq_true.mp hb
  obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp ha
  obtain ⟨w,hw,hl⟩ := h k hk
  have hu : len (flip s (read k)) ≤ 28 := by
    rw [len_flip _ (List.mem_range.mp hs), len, read_key, decode_pack]
    exact (length_le_of_eval hw).trans hl
  simp only [Bool.or_eq_true, beq_iff_eq] at hh
  rcases hh with ((rfl|rfl)|rfl)|rfl <;> simpa only [len_mirror, len_inv] using hu

end UnitriangularModularDiameter.Exact.ModEightBall
