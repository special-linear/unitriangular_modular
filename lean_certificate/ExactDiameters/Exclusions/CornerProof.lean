module

public import CornerSearch
public import ExactDiameters.Symmetry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Exhaustiveness of the two-sided corner test

For the five colors A,B,C,D,E record the signs of each color in word order.
At each occurrence of C, sample D and DE in the suffix, and B and AB in
the prefix. Pairing these records with the signs of C recovers the four
entries that involve both sides of the word. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Corner

open FixedModulus.Binary

set_option autoImplicit false

abbrev W := Word 5
variable {m : ℕ}

def entry (m : ℕ) (w : W) (i j : Fin 6) : R m := matrix (w.eval (m+1)) i j

def letter (m : ℕ) (t : ℤˣ) : R m := ((t : ℤ) : ZMod (m+1))

def signs (m : ℕ) (i : Fin 5) : W → Seq m
  | [] => []
  | (k,t)::w => if k = i then letter m t :: signs m i w else signs m i w

def values (m : ℕ) (i : Fin 5) (j : Fin 6) : W → Seq m
  | [] => []
  | (k,_)::w => if k = i then entry m w i.succ j :: values m i j w else values m i j w

def gaps (m : ℕ) (i u : Fin 5) : W → List ℕ
  | [] => []
  | (k,_)::w => if k = i then (signs m u w).length :: gaps m i u w else gaps m i u w

private theorem signs_mem (i : Fin 5) (w : W) :
    signs m i w ∈ strings m (signs m i w).length := by
  induction w with
  | nil => simp [signs, strings]
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    rw [signs]
    split
    · rw [List.length_cons, strings]
      apply List.mem_flatMap.mpr
      refine ⟨_, ih, ?_⟩
      rcases Int.units_eq_one_or t with rfl | rfl
      · exact .head _
      · exact .tail _ (.head _)
    exact ih

private theorem order_mem (i u : Fin 5) (w : W) (l : ℕ)
    (hl : (signs m u w).length ≤ l) :
    gaps m i u w ∈ orders (signs m i w).length l := by
  induction w generalizing l with
  | nil => simp [signs, gaps, orders]
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    rw [signs] at hl
    have hu : (signs m u w).length ≤ l := by split at hl <;> simp_all only [List.length_cons]; omega
    rw [gaps, signs]
    split
    · rw [List.length_cons, orders]
      exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hu),
        List.mem_map.mpr ⟨_, ih _ le_rfl, rfl⟩⟩
    exact ih _ hu

private theorem gap_le (i u : Fin 5) (w : W) :
    ∀ t ∈ gaps m i u w, t ≤ (signs m u w).length := by
  induction w with
  | nil => simp [gaps]
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    rw [gaps, signs]
    intro r hr
    have he : r ≤ (signs m u w).length := by
      split at hr
      · rcases List.mem_cons.mp hr with rfl | h
        · exact le_rfl
        exact ih _ h
      exact ih _ hr
    split <;> simp [he, he.trans (Nat.le_succ _)]

private theorem head_entry (w : W) (i : Fin 5) (j : Fin 6) (h : i.castSucc < j) :
    net (times (signs m i w) (values m i j w)) = entry m w i.castSucc j := by
  induction w with
  | nil =>
    change (0 : ZMod (m+1)) = (1 : SquareMatrix 5 (m+1)) i.castSucc j
    rw [Matrix.one_apply_ne h.ne]
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    unfold entry
    change _ = matrix (X k (t : ℤ) * Word.eval w (m+1)) i.castSucc j
    rw [row_update, signs, values]
    by_cases he : k = i
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, add_comm (matrix _ _ _)]
      change letter m t * entry m w i.succ j + net (times (signs m i w) (values m i j w)) = _
      rw [ih]
      rfl
    rw [ite_eq_right he, ite_eq_right he, ite_eq_right (by simpa using Ne.symm he :
      i.castSucc ≠ k.castSucc), add_zero]
    exact ih

private theorem adjacent (w : W) (i : Fin 5) : net (signs m i w) = entry m w i.castSucc i.succ := by
  rw [← head_entry _ _ _ (by simp [Fin.lt_def])]
  suffices times (signs m i w) (values m i i.succ w) = signs m i w by rw [this]
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    rw [signs, values]
    split
    · have h : entry m w i.succ i.succ = 1 := matrix_diagonal _ _
      rw [h]
      change (letter m t * 1) :: times (signs m i w) (values m i i.succ w) = _
      rw [ih, Fin.mul_one]
    exact ih

private theorem len_sums (l : Seq m) : (sums l).length = l.length + 1 := by
  induction l <;> simp_all [sums]

private theorem pick_values (i u : Fin 5) (hu : i.succ = u.castSucc) (j : Fin 6)
    (f : W → Seq m) (hhead : ∀ w, net (f w) = entry m w u.castSucc j)
    (hlen : ∀ w, (f w).length = (signs m u w).length)
    (hstep : ∀ k t w, ∃ r : R m, f ((k,t)::w) = if k = u then r :: f w else f w)
    (w : W) : pick (sums (f w)) (gaps m i u w) = values m i j w := by
  have hne : i ≠ u := by intro h; subst u; simp [Fin.ext_iff] at hu
  induction w with
  | nil => simp [gaps, values, pick]
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    obtain ⟨r, hr⟩ := hstep k t w
    rw [hr, gaps, values]
    by_cases hi : k = i
    · subst k
      rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl, hu]
      unfold pick at *
      rw [List.map_cons, ih, ← hhead, ← hlen]
      generalize f w = L
      cases L with
      | nil => rfl
      | cons x xs =>
        simp only [net, sums, List.reverse_cons, List.length_cons, List.headD_cons]
        rw [List.getElem?_append_right (by simp [len_sums]), List.length_reverse,
          len_sums, Nat.sub_self]
        rfl
    rw [ite_eq_right hi, ite_eq_right hi]
    split
    · rw [← ih]
      unfold pick
      apply List.map_congr_left
      intro q hq
      have h := gap_le (m := m) i u w q hq
      rw [sums, List.reverse_cons, List.getElem?_append_left (by
        rw [List.length_reverse, len_sums, hlen]; omega)]
    exact ih

private theorem dot_eq (x y : Seq m) : dot x y = net (times x y) := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => rw [dot, ih]; rfl

private theorem next (i u : Fin 5) (hu : i.succ = u.castSucc) (w : W) :
    pick (sums (signs m u w)) (gaps m i u w) = values m i u.succ w := by
  apply pick_values i u hu _ (signs m u) (fun w => adjacent w _) (fun _ => rfl)
  intro k t w
  exact ⟨letter m t, by rw [signs]⟩

private theorem further (i u : Fin 5) (hu : i.succ = u.castSucc)
    (j : Fin 6) (hj : u.castSucc < j) (w : W) :
    pick (sums (times (signs m u w) (values m u j w))) (gaps m i u w) =
      values m i j w := by
  apply pick_values i u hu _ (fun v => times (signs m u v) (values m u j v))
    (fun v => head_entry v _ _ hj)
  · intro v
    induction v with
    | nil => rfl
    | cons a v ih =>
      obtain ⟨k,t⟩ := a
      rw [signs, values]
      split
      · exact congrArg Nat.succ ih
      exact ih
  · intro k t v
    refine ⟨letter m t * entry m v u.succ j, ?_⟩
    rw [signs, values]
    split <;> rfl

private theorem choices_mem {w : W} {q : R m} {k : ℕ} (i : Fin 5)
    (he : entry m w i.castSucc i.succ = q) (hl : (signs m i w).length = k) :
    signs m i w ∈ choices q k := by
  subst k
  exact List.mem_filter.mpr ⟨signs_mem _ _, by rw [adjacent, he]; simp⟩

/-- Conditions on the last three colors. Reflection supplies the same
conditions on the first three colors, in the opposite order. -/
def Half (m : ℕ) (w : W) (q : R m) : Prop :=
  entry m w 3 4 = q ∧ entry m w 4 5 = q ∧ entry m w 3 5 = 0 ∧
  entry m w 2 4 = 0 ∧ entry m w 2 5 = 0

def lengthAt (m : ℕ) (w : W) (i : Fin 5) := (signs m i w).length

private theorem side_mem {w : W} {q : R m} {r extra : ℕ}
    (hw : Half m w q) (hb : r ≤ lengthAt m w 3) (ha : r ≤ lengthAt m w 4)
    (hl : lengthAt m w 3 + lengthAt m w 4 ≤ 2*r + extra) :
    ∃ l ∈ sides q r extra (signs m 2 w),
      l.cost + 2*r = lengthAt m w 3 + lengthAt m w 4 ∧
      l.inner = values m 2 4 w ∧ values m 2 5 w ∈ l.outer := by
  obtain ⟨eb, ea, eba, ec, eca⟩ := hw
  let i := lengthAt m w 3 - r
  let j := lengthAt m w 4 - r
  have bi : lengthAt m w 3 = r+i := by unfold i; omega
  have aj : lengthAt m w 4 = r+j := by unfold j; omega
  have hp : sums (times (signs m 3 w) (values m 3 5 w)) ∈ pairs q (signs m 3 w) (r+j) := by
    refine List.mem_flatMap.mpr ⟨_, choices_mem 4 ea aj, List.mem_filterMap.mpr
      ⟨_, order_mem 3 4 w _ aj.le, ?_⟩⟩
    have e : net (times (signs m 3 w) (values m 3 5 w)) = 0 :=
      (head_entry w 3 5 (by decide)).trans eba
    unfold net at e
    simp only [next 3 4 (by decide), show (4 : Fin 5).succ = 5 by rfl, e, ↓reduceIte]
  have hy : dot (signs m 2 w) (values m 2 4 w) = 0 := by
    rw [dot_eq, head_entry _ _ _ (by decide)]
    exact ec
  have hx : dot (signs m 2 w) (values m 2 5 w) = 0 := by
    rw [dot_eq, head_entry _ _ _ (by decide)]
    exact eca
  have hn := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hp)
  unfold sides
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨⟨i+j, pick (sums (signs m 3 w)) (gaps m 2 3 w),
    (pairs q (signs m 3 w) (r+j)).filterMap fun x =>
      let v := pick x (gaps m 2 3 w)
      if dot (signs m 2 w) v = 0 then some v else none⟩,
    ⟨i, by omega, _, choices_mem 3 eb bi, j, by omega, ?_⟩, ?_⟩
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    apply List.mem_map.mpr
    refine ⟨gaps m 2 3 w, List.mem_filter.mpr ⟨order_mem 2 3 w _ bi.le, ?_⟩, rfl⟩
    simp only [next 2 3 (by decide), show (3 : Fin 5).succ = 4 by rfl, hy, beq_self_eq_true]
  · refine ⟨by dsimp; omega, next 2 3 (by decide) w, List.mem_filterMap.mpr ⟨_, hp, ?_⟩⟩
    simp only [further 2 3 (by decide) 5 (by decide), hx, ↓reduceIte]

private theorem reflected_entry (w : W) (i j : Fin 6) :
    entry m (reflectedWord w) i j = entry m w j.rev i.rev := by
  unfold entry
  rw [reflect_eval]
  rfl

private theorem signs_append (u v : W) (i : Fin 5) :
    signs m i (u ++ v) = signs m i u ++ signs m i v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨k,t⟩ := a
    simp only [List.cons_append, signs, ih]
    split <;> rfl

private theorem reflected_signs (w : W) (i : Fin 5) :
    signs m i (reflectedWord w) = (signs m i.rev w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    have e : reflectedWord ((k,t)::w) = reflectedWord w ++ [(k.rev,t)] := by
      simp [reflectedWord]
    rw [e, signs_append, ih, signs, signs, signs]
    simp [Fin.rev_eq_iff, apply_ite]

private def before (m : ℕ) (i : Fin 6) (u : W) : W → Seq m
  | [] => []
  | (k,t)::w =>
    let l := before m i (u ++ [(k,t)]) w
    if k = 2 then entry m u i 2 :: l else l

private theorem before_reverse (i : Fin 6) (u w : W) :
    (values m 2 i.rev (reflectedWord (u ++ w))).reverse =
      (values m 2 i.rev (reflectedWord u)).reverse ++ before m i u w := by
  induction w generalizing u with
  | nil => simp [before]
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    rw [show u ++ (k,t)::w = (u ++ [(k,t)]) ++ w by simp, ih]
    rw [show reflectedWord (u ++ [(k,t)]) = (k.rev,t) :: reflectedWord u by simp [reflectedWord]]
    rw [values, before, reflected_entry, Fin.rev_rev]
    have h : k.rev = 2 ↔ k = 2 := by rw [Fin.rev_eq_iff]; rfl
    simp only [h, show (2 : Fin 5).succ.rev = 2 by rfl]
    split <;> simp

/-- Only the middle generator moves a contribution across the cut separating
the first three rows from the last three. -/
private def partialSum (m : ℕ) (u w : W) (i j : Fin 6) : ZMod (m+1) :=
  matrix (u.eval (m+1)) i 0 * matrix (w.eval (m+1)) 0 j +
  matrix (u.eval (m+1)) i 1 * matrix (w.eval (m+1)) 1 j +
  matrix (u.eval (m+1)) i 2 * matrix (w.eval (m+1)) 2 j

private theorem split_sum (u w : W) (i j : Fin 6) (hj : 2 < j) :
    dot (times (signs m 2 w) (before m i u w)) (values m 2 j w) =
      partialSum m u w i j := by
  induction w generalizing u with
  | nil =>
    change (0 : ZMod (m+1)) = _
    unfold partialSum
    have he : matrix (Word.eval ([] : W) (m+1)) = 1 := rfl
    simp [he, show (0 : Fin 6) ≠ j by omega,
      show (1 : Fin 6) ≠ j by omega, hj.ne]
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    specialize ih (u ++ [(k,t)])
    have hu : Word.eval (u ++ [(k,t)]) (m+1) = u.eval (m+1) * X k (t : ℤ) := by
      rw [Word.eval_append]
      change _ * (X k (t : ℤ) * 1) = _
      rw [mul_one]
    have hw : Word.eval ((k,t)::w) (m+1) = X k (t : ℤ) * Word.eval w (m+1) := rfl
    rw [signs, values, before]
    by_cases h : k = 2
    · subst k
      simp only [↓reduceIte, times, List.zipWith_cons_cons, dot]
      change ((t : ℤ) : ZMod (m+1)) * matrix (u.eval (m+1)) i 2 *
          matrix (Word.eval w (m+1)) 3 j + _ = _
      unfold times at ih
      rw [ih]
      unfold partialSum
      rw [hu, hw, row_update, row_update, row_update, other _ _ _ _ _ (by decide),
        other _ _ _ _ _ (by decide), other _ _ _ _ _ (by decide)]
      simp [show (2 : Fin 5).castSucc = 2 by rfl, show (2 : Fin 5).succ = 3 by rfl]
      ring
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ih]
    unfold partialSum
    rw [hu, hw, row_update, row_update, row_update]
    have right (r : Fin 6) : matrix (u.eval (m+1) * X k (t : ℤ)) i r =
        matrix (u.eval (m+1)) i r + if r = k.succ then
          ((t : ℤ) : ZMod (m+1)) * matrix (u.eval (m+1)) i k.castSucc else 0 := by
      split
      · subst r; exact col _ _ _ _
      · rename_i hn; rw [other _ _ _ _ _ hn, add_zero]
    rw [right, right, right]
    by_cases h0 : k = 0
    · subst k
      simp [show (0 : Fin 5).castSucc = 0 by rfl, show (0 : Fin 5).succ = 1 by rfl]
      ring_nf
      rfl
    by_cases h1 : k = 1
    · subst k
      simp [show (1 : Fin 5).castSucc = 1 by rfl, show (1 : Fin 5).succ = 2 by rfl]
      ring_nf
      rfl
    have hk : ∀ l : Fin 5, l ≠ 0 → l ≠ 1 → l ≠ 2 →
        (0 : Fin 6) ≠ l.succ ∧ (1 : Fin 6) ≠ l.succ ∧ (2 : Fin 6) ≠ l.succ ∧
        (0 : Fin 6) ≠ l.castSucc ∧ (1 : Fin 6) ≠ l.castSucc ∧
        (2 : Fin 6) ≠ l.castSucc := by decide
    obtain ⟨e0,e1,e2,e3,e4,e5⟩ := hk k h0 h1 h
    rw [ite_eq_right e0, ite_eq_right e1, ite_eq_right e2,
      ite_eq_right e3, ite_eq_right e4, ite_eq_right e5]
    simp
    rfl

private theorem cross (w : W) (i j : Fin 6) (hi : i = 0 ∨ i = 1) (hj : 2 < j) :
    dot (times (signs m 2 w) (values m 2 i.rev (reflectedWord w)).reverse)
      (values m 2 j w) = entry m w i j := by
  have he := before_reverse (m := m) i [] w
  change _ = [].reverse ++ _ at he
  simp only [List.reverse_nil, List.nil_append] at he
  rw [he, split_sum _ _ _ _ hj]
  unfold partialSum entry
  have hid : matrix (Word.eval ([] : W) (m+1)) = 1 := rfl
  rcases hi with rfl | rfl <;> simp [hid] <;> rfl

/-- The two side tests, the middle net and the four crossing entries. -/
def Target (q z : R m) (g : Unitriangular 5 (m+1)) : Prop :=
  let a := matrix g
  a 0 1 = q ∧ a 1 2 = q ∧ a 2 3 = q ∧ a 3 4 = q ∧ a 4 5 = q ∧
  a 0 2 = 0 ∧ a 1 3 = 0 ∧ a 2 4 = 0 ∧ a 3 5 = 0 ∧
  a 0 3 = 0 ∧ a 1 4 = 0 ∧ a 2 5 = 0 ∧ a 0 4 = 0 ∧ a 1 5 = 0 ∧ a 0 5 = z

private theorem total_length (m : ℕ) (w : W) :
    lengthAt m w 0 + lengthAt m w 1 + lengthAt m w 2 +
      lengthAt m w 3 + lengthAt m w 4 = w.length := by
  unfold lengthAt
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨k,t⟩ := a
    fin_cases k <;> norm_num [signs] <;> omega

/-- No shorter list of signs can produce the required adjacent residue. -/
def minimum (q : R m) (r : ℕ) : Bool :=
  (List.range r).all fun k => (choices q k).isEmpty

private theorem length_lower {q : R m} {r : ℕ} (h : minimum q r = true)
    (w : W) (i : Fin 5) (he : entry m w i.castSucc i.succ = q) :
    r ≤ lengthAt m w i := by
  by_contra! hlt
  have hn := List.all_eq_true.mp h _ (List.mem_range.mpr hlt)
  have hx := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem
    (choices_mem i he (k := lengthAt m w i) rfl))
  rw [hx] at hn
  contradiction

/-- An exhaustive test of the two sets of interleavings rules out all words
up to the sum of the five individual minima plus the allowed excess. -/
theorem excludes {g : Unitriangular 5 (m+1)} {q z : R m} {r extra : ℕ}
    (ht : Target q z g) (hmin : minimum q r = true)
    (hc : check q z r extra = true) : Excludes g (5*r+extra) := by
  intro w hw
  by_contra! hl
  rw [← hw] at ht
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,abc,bcd,cde,abcd,bcde,abcde⟩ := ht
  have h0 := length_lower hmin w 0 a
  have h1 := length_lower hmin w 1 b
  have h2 := length_lower hmin w 2 c
  have h3 := length_lower hmin w 3 d
  have h4 := length_lower hmin w 4 e
  have hwlen := total_length m w
  let i := lengthAt m w 2 - r
  have hi : lengthAt m w 2 = r+i := by unfold i; omega
  have hleft : Half m (reflectedWord w) q := by
    unfold Half
    simp only [reflected_entry]
    exact ⟨b,a,ab,bc,abc⟩
  have hright : Half m w q := ⟨d,e,de,cd,cde⟩
  have l3 : lengthAt m (reflectedWord w) 3 = lengthAt m w 1 := by
    unfold lengthAt; rw [reflected_signs, List.length_reverse]; rfl
  have l4 : lengthAt m (reflectedWord w) 4 = lengthAt m w 0 := by
    unfold lengthAt; rw [reflected_signs, List.length_reverse]; rfl
  obtain ⟨l, hls, hlc, hly, hlx⟩ := side_mem (extra := extra-i) hleft
    (r := r) (by omega) (by omega) (by omega)
  obtain ⟨s, hrs, hrc, hrw, hrv⟩ := side_mem (extra := extra-i) hright h3 h4 (by omega)
  rw [reflected_signs, show (2 : Fin 5).rev = 2 by rfl] at hls
  have hm := List.all_eq_true.mp (List.all_eq_true.mp hc i
    (List.mem_range.mpr (by omega))) _ (choices_mem 2 c hi)
  have h := List.all_eq_true.mp (List.all_eq_true.mp hm l hls) s hrs
  have hcost : ¬ extra-i < l.cost + s.cost := by omega
  have h11 := cross (m := m) w 1 4 (.inr rfl) (by decide)
  have h01 := cross (m := m) w 0 4 (.inl rfl) (by decide)
  have h10 := cross (m := m) w 1 5 (.inr rfl) (by decide)
  have h00 := cross (m := m) w 0 5 (.inl rfl) (by decide)
  rw [show (1 : Fin 6).rev = 4 by rfl] at h11 h10
  rw [show (0 : Fin 6).rev = 5 by rfl] at h01 h00
  have e11 : entry m w 1 4 = 0 := bcd
  have e10 : entry m w 1 5 = 0 := bcde
  have e01 : entry m w 0 4 = 0 := abcd
  have e00 : entry m w 0 5 = z := abcde
  simp only [hly, hrw, hcost, decide_false, h11, e11, bne_self_eq_false, Bool.false_or] at h
  have hx := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨_, hlx, rfl⟩)
  simp only [h01, e01, bne_self_eq_false, Bool.false_or] at hx
  have hv := List.all_eq_true.mp hx _ hrv
  simp [h10, h00, e10, e00] at hv

end UnitriangularModularDiameter.Exact.Corner
