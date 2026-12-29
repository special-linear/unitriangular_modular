module

public import ExactDiameters.Lifts.QuarticOrientation
public import ExactDiameters.Common.ColumnLift
import Mathlib.Tactic.FinCases

/-! # Certifying upper estimates on the embedded size-six subgroup

The distance labels need not be exact. A decreasing neighbor for every
nonzero key is sufficient. No property of the table generator enters
the proof. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.QuarticBall

open FixedModulus.Binary

set_option autoImplicit false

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

noncomputable def model : ColumnLift.Encoding 6 4 E where
  pack := pack
  decode := decode
  encode := pack_decode
  restore := decode_pack
  col := col
  col_one := rfl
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

theorem run_le (w : Path) : len (run w) ≤ w.length := model.path_le w

variable {a : ByteArray}

private theorem desc_step (b : E) (hz : col b = 0) (i : Color) (hi : i.val < 5) (d : ℕ)
    (h : smaller a b d i = true) :
    ∃ c : E, col c = col b ∧ dist a (base c) < d ∧ len b ≤ len c + 1 := by
  have stable (n : Bool) : col (move b (i,n)) = col b := by
    have hu : b.a06 = 0 ∧ b.a16 = 0 ∧ b.a26 = 0 ∧ b.a36 = 0 ∧ b.a46 = 0 ∧ b.a56 = 0 := by
      unfold col at hz
      repeat' apply And.intro
      all_goals apply Fin.ext; change _ = 0; omega
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hu
    fin_cases i <;> first | exact ((by decide : ¬ _) hi).elim |
      simp [col, move, left, h0, h1, h2, h3, h4, h5]
  simp only [smaller, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hp|hn
  · refine ⟨move b (i,false),?_,hp,model.move_back b _⟩
    exact stable _
  · refine ⟨move b (i,true),?_,hn,model.move_back b _⟩
    exact stable _

theorem subgroup_bound (ha : every (descends a) size = true)
    (b : E) (hz : col b = 0) : len b ≤ dist a (base b) := by
  apply model.descent (fun c => dist a (base c)) _ b hz
  intro x hx
  change col x = 0 at hx
  have hd := every_spec ha _ (base_lt x)
  simp only [descends, read_base hx, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
  by_cases h0 : base x = 0
  · have he := read_base hx
    rw [h0] at he
    exact .inl he.symm
  obtain ⟨c,hc,hl,ht⟩ : ∃ c, col c = col x ∧ dist a (base c) < dist a (base x) ∧
      len x ≤ len c + 1 := by
    rcases hd.2 with ((((he|h1)|h2)|h3)|h4)|h5
    · contradiction
    · exact desc_step x hx 0 (by decide) _ h1
    · exact desc_step x hx 1 (by decide) _ h2
    · exact desc_step x hx 2 (by decide) _ h3
    · exact desc_step x hx 3 (by decide) _ h4
    · exact desc_step x hx 4 (by decide) _ h5
  exact .inr ⟨c,hc.trans hx,hl,ht⟩

end UnitriangularModularDiameter.Exact.QuarticBall
