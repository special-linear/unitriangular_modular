module

public import BinaryBall
public import ExactDiameters.Common.Columns
public import ExactDiameters.Exclusions.BinaryProof
meta import BinaryBall

/-! # Lifting the binary ball from size eight to size nine

Use the leading 28 bits as a key for the subgroup with zero strict last
column. A descent to key zero proves the table's upper estimates. For
each last column, undo a fixed clearing path on each subgroup element.
Only lifts with total estimate larger than 43 need a further test. -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.BinaryBall

open FixedModulus.Binary

set_option autoImplicit false

abbrev G := Unitriangular 8 2

def pos (r c : Fin 9) := c.val * (c.val-1) / 2 + r.val

noncomputable def decode (k : ℕ) : G :=
  ofUpper fun r c => BinaryFlag.bit k (pos r c)

private theorem read_bit {i j : Fin 9} (h : i < j) (k : ℕ) :
    matrix (decode k) i j = BinaryFlag.bit k (pos i j) := ofUpper_entry _ h

private theorem zero : decode 0 = 1 := by
  apply ext_upper
  intro i j h
  rw [read_bit h]
  exact (show BinaryFlag.bit 0 (pos i j) = 0 by simp [BinaryFlag.bit]).trans
    (Matrix.one_apply_ne h.ne).symm

private theorem patterns :
    ∀ (i : Fin 8) (r c : Fin 9), r < c →
      ((adjacent i.val).testBit (pos r c) = decide (r = i.castSucc ∧ i.succ = c)) ∧
      ((mask i.val).testBit (pos r c) = decide (r = i.castSucc ∧ i.succ < c)) ∧
      (r = i.castSucc → 1 + pos r c = pos i.succ c) := by native_decide

private theorem moved (k : ℕ) (i : Fin 8) :
    decode (move i.val k) = X i 1 * decode k := by
  have add (b t : Bool) :
      (if (b ^^ t) then (1 : ZMod 2) else 0) =
        (if b then 1 else 0) + (if t then 1 else 0) := by
    cases b <;> cases t <;> decide
  apply ext_upper
  intro r c h
  obtain ⟨ha,hb,hp⟩ := patterns i r c h
  rw [row_update, read_bit h, read_bit h]
  simp only [move, BinaryFlag.bit, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, ha, hb, add, Int.cast_one, one_mul]
  by_cases hr : r = i.castSucc
  · have hc : i.succ ≤ c := by rw [hr, Fin.lt_def, Fin.val_castSucc] at h; exact h
    rcases hc.eq_or_lt with he | he
    · subst c
      simp [hr, matrix_diagonal]
    simp [hr, he, he.ne, show 1 + pos i.castSucc c = pos i.succ c from hr ▸ hp hr,
      read_bit he, BinaryFlag.bit]
  simp [hr]

private theorem self_cancel (k : ℕ) (i : Fin 8) :
    decode (move i.val (move i.val k)) = decode k := by
  have he : X (m := 2) i 1 = X i (-1) := by
    apply matrix_injective
    rw [matrix_letter, matrix_letter, show ((-1 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) by decide]
  rw [moved, moved]
  conv => lhs; lhs; rw [he]
  simp [X]

private theorem triangle_move (k : ℕ) (i : Fin 8) :
    wordLength (decode k) ≤ 1 + wordLength (decode (move i.val k)) := by
  have h := length_mul (X i 1) (decode (move i.val k))
  rw [← moved, self_cancel] at h
  have hl : wordLength (X (m := 2) i 1) ≤ 1 :=
    (wordLength_le_iff _ _).mpr ⟨[(i,1)], by change X _ _ * 1 = _; rw [mul_one]; rfl, le_rfl⟩
  omega

private theorem triangle_run (k : ℕ) (w : Path) :
    wordLength (decode k) ≤ w.length + wordLength (decode (run k w)) := by
  induction w generalizing k with
  | nil => simp [run]
  | cons i w ih =>
    have h := triangle_move k i
    have := ih (move i.val k)
    rw [show run k (i::w) = run (move i.val k) w by rfl, List.length_cons]
    omega

private theorem run_mul (k l : ℕ) (w : Path) :
    decode (run k w) = decode (run l w) * (decode l)⁻¹ * decode k := by
  induction w generalizing k l with
  | nil => simp [run]
  | cons i w ih =>
    change decode (run (move i.val k) w) = decode (run (move i.val l) w) * _ * _
    rw [ih _ (move i.val l), moved, moved, mul_inv_rev]
    simp [mul_assoc]

private theorem undo (k : ℕ) (w : Path) :
    decode (run (run k w) w.reverse) = decode k := by
  induction w generalizing k with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, run, List.foldl_append]
    change decode (move i.val (run (run (move i.val k) w) w.reverse)) = _
    rw [moved, ih, ← moved, self_cancel]

private theorem every_spec {f : ℕ → Bool} {n : ℕ} (h : every f n = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hl
    · exact h.1
    exact ih h.2 k hl

private theorem less_size {k : ℕ} (hk : k < size) (i : Fin 7) : move i.val k < size := by
  have ha : adjacent i.val < 2^28 := (by decide : ∀ j : Fin 7, adjacent j.val < 2^28) i
  have hr : k >>> 1 < 2^28 := lt_of_le_of_lt (Nat.shiftRight_le k 1) hk
  apply Nat.xor_lt_two_pow (n := 28) hk
  apply Nat.or_lt_two_pow ha
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow _ hr

/-- The table need only give one descending move at each nonzero key. -/
theorem subgroup_bound {a : ByteArray} (ha : validate a = true) (k : ℕ) (hk : k < size) :
    wordLength (decode k) ≤ distance a k := by
  suffices ∀ d k, k < size → distance a k = d → wordLength (decode k) ≤ d from
    this _ k hk rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hx hd
    have ht := (Bool.and_eq_true_iff.mp (every_spec ha x hx)).2
    have go (i : Fin 7) (hs : smaller a x (distance a x) i.val = true) :
        wordLength (decode x) ≤ d := by
      have hl := of_decide_eq_true hs
      rw [hd] at hl
      have hu := ih _ hl _ (less_size hx i) rfl
      have hm := triangle_move x i.castSucc
      rw [Fin.val_castSucc] at hm
      omega
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with ((((((he | h) | h) | h) | h) | h) | h) | h
    · rw [he, zero]
      exact (wordLength_le_iff _ _).mpr ⟨[], rfl, Nat.zero_le _⟩
    · exact go 0 h
    · exact go 1 h
    · exact go 2 h
    · exact go 3 h
    · exact go 4 h
    · exact go 5 h
    · exact go 6 h

private theorem reflected_bit (k : ℕ) (u : Fin 36) :
    (reflectBits k).testBit u.val = k.testBit mirrorPos[u.val] := by
  let f (t : ℕ) (i : Fin 36) := if k.testBit mirrorPos[i.val] then t ||| weights[i.val] else t
  have aux (l : List (Fin 36)) (t : ℕ) : (l.foldl f t).testBit u.val =
      (t.testBit u.val || (decide (u ∈ l) && k.testBit mirrorPos[u.val])) := by
    induction l generalizing t with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons, ih]
      by_cases he : i = u
      · subst i
        cases h : k.testBit mirrorPos[u.val] <;> simp [f, h, weights]
      cases h : k.testBit mirrorPos[i.val] <;>
        simp [f, weights, h, ← Fin.ext_iff, he, Ne.symm he]
  simpa [reflectBits, f] using aux (List.finRange 36) 0

private theorem reflection (k : ℕ) :
    wordLength (decode (reflectBits k)) = wordLength (decode k) := by
  apply length_reflect
  ext i j
  change _ = matrix (decode k) j.rev i.rev
  rcases lt_trichotomy i j with h | rfl | h
  · have hr : j.rev < i.rev := by simpa
    rw [read_bit h, read_bit hr]
    have hi := (by native_decide : ∀ i j : Fin 9, i < j → pos i j < 36) i j h
    have he := (by native_decide : ∀ i j : Fin 9, ∀ h : pos i j < 36,
      i < j → mirrorPos[pos i j] = pos j.rev i.rev) i j hi h
    have hb := reflected_bit k ⟨pos i j,hi⟩
    unfold BinaryFlag.bit
    rw [hb, he]
  · rw [matrix_diagonal, matrix_diagonal]
  · rw [matrix_of_lt _ h, matrix_of_lt _ (by simpa)]

private theorem inv_sound (k : ℕ) (h : (inversePair k).1 = 0) :
    decode (inversePair k).2 = (decode k)⁻¹ := by
  let f (s : ℕ × ℕ) (i : ℕ) :=
    let v := (s.1 >>> (i*(i+1)/2)) % (2^(i+1))
    inverseStep s (paths[v % 256].filter fun j => decide (j.val ≤ i))
  have aux (l : List ℕ) (s : ℕ × ℕ) (hs : decode s.1 = decode s.2 * decode k) :
      decode (l.foldl f s).1 = decode (l.foldl f s).2 * decode k := by
    induction l generalizing s with
    | nil => exact hs
    | cons i l ih =>
      rw [List.foldl_cons]
      refine ih (f s i) ?_
      unfold f
      generalize (List.filter _ _) = w
      unfold inverseStep
      dsimp only
      rw [run_mul _ s.2, hs]
      simp [mul_assoc]
  have he : decode (inversePair k).1 = decode (inversePair k).2 * decode k :=
    aux _ (k,0) (by simp [zero])
  rw [h, zero] at he
  exact eq_inv_of_mul_eq_one_left he.symm

variable {a : ByteArray} {k budget depth : ℕ}

private theorem strip_sound (ha : validate a = true) (h : strip a k budget = true) :
    wordLength (decode k) ≤ budget := by
  simp only [strip, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (triangle_run k _).trans ((Nat.add_le_add_left (subgroup_bound ha _ h.1) _).trans
    (by rw [add_comm]; exact h.2))

private theorem test_sound (ha : validate a = true) (h : test a k budget = true) :
    wordLength (decode k) ≤ budget := by
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h|h) | ⟨he,h|h⟩
  · exact strip_sound ha h
  · rw [← reflection]; exact strip_sound ha h
  · rw [← length_inv, ← inv_sound _ he]; exact strip_sound ha h
  · rw [← length_inv, ← inv_sound _ he, ← reflection]; exact strip_sound ha h

private theorem solves_sound (ha : validate a = true) (h : solves a k budget depth = true) :
    wordLength (decode k) ≤ budget := by
  induction depth generalizing k budget with
  | zero => exact test_sound ha h
  | succ depth ih =>
    rw [solves, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    rcases h with h | ⟨hb,h | h⟩
    · exact test_sound ha h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := triangle_move k i
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := triangle_move (reflectBits k) i
      rw [← reflection]
      omega

private theorem lift_sound (ha : validate a = true) (h : lift a k = true) (hk : k < size)
    (v : Fin 256) : wordLength (decode (run k paths[v.val].reverse)) ≤ 43 := by
  have hd : distance a k < 35 := Nat.lt_succ_of_le
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (every_spec ha k hk)).1)
  by_cases he : 43 < distance a k + paths[v.val].length
  · rw [lift, dite_eq_left hd] at h
    have hm : paths[v.val] ∈ difficult[distance a k] := by
      simp only [difficult, Vector.getElem_ofFn, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩, he⟩
    have ht := List.all_eq_true.mp h _ hm
    simp only [Bool.or_eq_true] at ht
    rcases ht with (ht|ht)|ht <;> exact solves_sound ha ht
  have hu := triangle_run (run k paths[v.val].reverse) paths[v.val].reverse.reverse
  rw [undo, List.length_reverse, List.length_reverse] at hu
  have := subgroup_bound ha k hk
  omega

private theorem bits (n : ℕ) (f : ℕ → Bool) :
    ∃ k < 2^n, ∀ i < n, k.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    refine ⟨k ||| (if f n then 2^n else 0), Nat.or_lt_two_pow
      (hk.trans (by rw [pow_succ]; omega)) ?_, ?_⟩
    · split <;> rw [pow_succ] <;> omega
    intro i hi
    rw [Nat.testBit_or]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hl
    · cases e : f i <;> simp [Nat.testBit_lt_two_pow hk]
    split <;> simp [h _ hl, hl.ne.symm]

private theorem bit_of (x : ZMod 2) : (if x = 1 then 1 else 0 : ZMod 2) = x :=
  (by decide : ∀ t : ZMod 2, (if t = 1 then 1 else 0) = t) x

private theorem key_exists (g : G) : ∃ k : ℕ, decode k = g := by
  classical
  let f (t : ℕ) := decide (∃ i j : Fin 9, i < j ∧ pos i j = t ∧ matrix g i j = 1)
  obtain ⟨k,_,hk⟩ := bits 36 f
  refine ⟨k, ext_upper ?_⟩
  intro i j hij
  have hpos := (by native_decide : ∀ i j : Fin 9, i < j → pos i j < 36) i j hij
  have hinj : ∀ i j r c : Fin 9, i < j → r < c → pos r c = pos i j → r = i ∧ c = j := by
    native_decide
  have he : f (pos i j) = true ↔ matrix g i j = 1 := by
    unfold f
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨r,c,h,he,hm⟩
      obtain ⟨rfl,rfl⟩ := hinj i j r c hij h he
      exact hm
    exact fun h => ⟨i,j,hij,rfl,h⟩
  rw [read_bit hij, BinaryFlag.bit, hk _ hpos]
  simp only [he]
  exact bit_of _

private theorem last_read (k : ℕ) (i : Fin 8) :
    lastColumn (decode k) i = BinaryFlag.bit k (28 + i.val) := by
  exact read_bit (Fin.castSucc_lt_last i) k

private theorem clear (k : ℕ) :
    ∃ (v : Fin 256) (r : ℕ), r < size ∧ decode (run r paths[v.val].reverse) = decode k := by
  let v : Fin 256 := ⟨(k >>> 28) % 256, by omega⟩
  let j := v.val <<< 28
  let w := paths[v.val]
  have hs : lastColumn (decode k) = lastColumn (decode j) := by
    funext i
    rw [last_read, last_read]
    have he : j.testBit (28+i.val) = k.testBit (28+i.val) := by
      change (((k >>> 28) % 2^8) <<< 28).testBit _ = _
      rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [i.isLt]
    rw [BinaryFlag.bit, BinaryFlag.bit, he]
  have hz : lastColumn (decode (run j w)) = 0 := by
    have hc : ∀ (u : Fin 256) (i : Fin 8),
        (run (u.val <<< 28) paths[u.val]).testBit (28 + i.val) = false := by native_decide
    funext i
    rw [last_read, BinaryFlag.bit, hc v i]
    rfl
  have hc : lastColumn (decode (run k w)) = 0 := by
    rw [run_mul k j, lastColumn_mul _ hs, inv_mul_cancel_right]
    exact hz
  let r := run k w % 2^28
  have hr : r < size := Nat.mod_lt _ (by decide : 0 < 2^28)
  have he : decode r = decode (run k w) := by
    apply ext_upper
    intro i c hi
    cases c using Fin.lastCases with
    | last =>
      obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
      change lastColumn (decode r) i = lastColumn (decode (run k w)) i
      have hh : r < 2^(28+i.val) := lt_of_lt_of_le hr
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 28 i.val))
      rw [last_read, BinaryFlag.bit, Nat.testBit_lt_two_pow hh, hc]
      rfl
    | cast c =>
      have hp := (by native_decide : ∀ (i : Fin 9) (c : Fin 8), i < c.castSucc →
          pos i c.castSucc < 28) i c hi
      rw [read_bit hi, read_bit hi]
      simp only [r, BinaryFlag.bit, Nat.testBit_mod_two_pow, hp, decide_true, Bool.true_and]
  refine ⟨v,r,hr,?_⟩
  change decode (run r w.reverse) = _
  rw [run_mul r (run k w), he, inv_mul_cancel_right, undo]

/-- Every size-nine matrix is a lift of a subgroup key. All lifts pass
either the length-sum bound or one of the checked reductions. -/
theorem covers {depth : ℕ} (ht : certificate depth = true) : Covers 8 2 44 [] := by
  intro g hg
  obtain ⟨k,rfl⟩ := key_exists g
  obtain ⟨v,r,hr,he⟩ := clear k
  obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp ht
  have h := lift_sound ha (every_spec hl r hr) hr v
  rw [he] at h
  exact (Nat.not_lt_of_ge hg.1 (Nat.lt_succ_of_le h)).elim

end UnitriangularModularDiameter.Exact.BinaryBall
