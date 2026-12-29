module

public import ExactDiameters.Six.Chart.FoldedDescent
public import SixBatches
public import ExactDiameters.Six.Chart.FoldedBits

/-! # Testing short products and the effect of alternate column lifts -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

open Fin.CommRing

variable {q radius target cap : ℕ} {a : ByteArray} {c : Chart} {ps : Plans q}
    {b y : E q} {p : Lift q}

theorem reverse_cost (q : ℕ) (w : Path) : len (run q (reverse w)) ≤ w.length := by
  simpa only [reverse, List.length_map, List.length_reverse] using run_le q (reverse w)

theorem plan_cost (hp : ps = plans q radius) (v : ℕ) :
    len (get ps v).build ≤ (get ps v).first.length ∧
    len (get ps v).clear ≤ (get ps v).first.length ∧
    len (get ps v).other ≤ (get ps v).last.length := by
  simp only [hp, get, plans, Vector.getElem_ofFn, plan]
  exact ⟨reverse_cost _ _,run_le _ _,run_le _ _⟩

noncomputable def search (ha : valid q c a cap = true) (hp : ps = plans q radius) :
    ColumnLift.Search (model q) where
  price := fun b => (get ps (col b)).first.length
  otherPrice := fun b => (get ps (col b)).last.length
  clear := fun b => (get ps (col b)).clear
  other := fun b => (get ps (col b)).other
  estimate := estimate c a
  first_le := fun b => (plan_cost hp (col b)).2.1
  other_le := fun b => (plan_cost hp (col b)).2.2
  bound := subgroup_bound ha
  short := short ps c a
  short_eq := by intros; rfl
  test := test ps c a
  test_eq := by intros; rfl
  steps := steps
  solves := solves ps c a
  init := by intros; rw [solves]
  next := by intros; rw [solves]; rfl

theorem tryFull_sound {keys : List ℕ} (ha : valid q c a cap = true) (hp : ps = plans q radius)
    (ht : 0 < target) (hy : target ≤ len y)
    (h : tryFull ps c a keys target y = true) : exceptional keys y = true := by
  have fail {d : ℕ} (hs : solves ps c a y (target-1) d = true) : False := by
    have hu : len y ≤ target-1 :=
      (search ha hp).solves_sound (budget := target-1) (b := y) (depth := d) hs
    omega
  simp only [tryFull, Bool.or_eq_true] at h
  rcases h with (((h|h)|h)|h)|h <;> first | exact h | exact (fail h).elim

theorem inv_mul (b c : E q) : inv (mul b c) = mul (inv c) (inv b) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
  rw [decode_inv, decode_mul, decode_mul, decode_inv, decode_inv, mul_inv_rev]

theorem inv_twice (b : E q) : inv (inv b) = b := by
  apply Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
  rw [decode_inv, decode_inv, inv_inv]

theorem inv_zero (hb : col b = 0) : col (inv b) = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col hb
  simp [col,inv,pushDigit,h0,h1,h2,h3,h4]

theorem mul_zero_column {u : E q} (hb : col b = 0) (hu : col u = 0) : col (mul b u) = 0 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := zero_col hb
  obtain ⟨f0,f1,f2,f3,f4⟩ := zero_col hu
  simp [col,mul,pushDigit,h0,h1,h2,h3,h4,f0,f1,f2,f3,f4]

theorem changed_price (w : Path) (b : E q) (p : Lift q) :
    len (mul p.build (inv b)) ≤ len (mul b (change p w)) + w.length := by
  have he : mul b (change p w) = mul (inv (mul p.build (inv b))) (run q (reverse w)) := by
    apply Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
    rw [change, decode_mul, decode_mul, decode_inv, decode_mul, decode_inv, decode_mul,
      decode_inv, mul_inv_rev, inv_inv, mul_assoc]
  have hl := length_mul (decode (mul b (change p w))) (decode (run q (reverse w)))⁻¹
  rw [he, decode_mul, decode_inv, mul_inv_cancel_right, length_inv, length_inv] at hl
  rw [he, len, len]
  conv => rhs; lhs; rw [decode_mul, decode_inv]
  exact hl.trans (Nat.add_le_add_left (reverse_cost q w) _)

theorem moved_row_eq (u b : E q) : movedRow u (row b) = row (mul b u) := by
  simp only [movedRow, row, mul, join, head_push, drop_push]

theorem moved_block_eq (u b : E q) : movedBlock u (block b) = block (mul b u) := by
  simp only [movedBlock, block, mul, join, head_push, drop_push]

theorem not_cheap (ha : valid q c a cap = true)
    (hb : col b = 0) (hy : target ≤ len (mul p.build (inv b)))
    (w : Path) (hw : goodAlt p (alternative p w) = true) :
    cheap c a (alternative p w) (address c (movedBlock (change p w) (block b)))
      (target-p.first.length) (row b) = false := by
  simp only [goodAlt, alternative, Bool.and_eq_true, beq_iff_eq] at hw
  have hw' : w.length ≤ p.first.length := of_decide_eq_true hw.2
  have hd := subgroup_bound ha _ (mul_zero_column hb hw.1.2)
  have hl := changed_price w b p
  have he : target - p.first.length ≤ estimate c a (mul b (change p w)) := by omega
  simp only [cheap, alternative, atN_ofFn _ (row_lt b), moved_row_eq, moved_block_eq,
    decide_eq_false_iff_not]
  exact Nat.not_lt_of_ge he

end UnitriangularModularDiameter.Exact.FoldedSix
