module

public import ExactDiameters.Binary.WindowMatrix
import Std.Tactic.BVDecide

/-! # Distances along binary sweeping paths -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 800000

theorem move_twice (g : Key) (c : Fin 9) : move (move g c) c = g := by
  obtain ⟨hx,hv,_⟩ := elementary c g.x g.v
  simp [move, hx, hv]

theorem travel_append (g : Key) (w u : Path) :
    travel g (w ++ u) = travel (travel g w) u := List.foldl_append

theorem travel_x (g : Key) (w : Path) : (travel g w).x = run g.x w := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih => exact ih (move g i)

theorem travel_back (g : Key) (w : Path) : travel (travel g w) w.reverse = g := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, travel_append]
    change move (travel (travel (move g i) w) w.reverse) i = g
    rw [ih, move_twice]

theorem run_back (x : W) (w : Path) : run (run x w) w.reverse = x := by
  have ht := congrArg Key.x (travel_back (embed x) w)
  rw [travel_x, travel_x] at ht
  exact ht

theorem short_move (g : Key) (i : Fin 9) : len g ≤ len (move g i) + 1 := by
  have ht := length_mul (X i 1) (decode (move g i))
  rw [← decode_move, move_twice] at ht
  have hl : wordLength (X (m := 2) i 1) ≤ 1 :=
    (wordLength_le_iff _ _).mpr ⟨[(i,1)], by change X _ _ * 1 = _; rw [mul_one]; rfl, le_rfl⟩
  unfold len
  omega

theorem short_move9 (x : W) (i : Fin 8) : size9 x ≤ size9 (move9 i.val x) + 1 := by
  have ht := length_mul (X i 1) (small (move9 i.val x))
  have hi := (elementary i.castSucc x 0).1
  rw [Fin.val_castSucc] at hi
  rw [← small_move, hi] at ht
  have hl : wordLength (X (m := 2) i 1) ≤ 1 :=
    (wordLength_le_iff _ _).mpr ⟨[(i,1)], by change X _ _ * 1 = _; rw [mul_one]; rfl, le_rfl⟩
  unfold size9
  omega

theorem short_run (x : W) (w : Path) : size9 x ≤ size9 (run x w) + w.length := by
  induction w generalizing x with
  | nil => simp [run]
  | cons i w ih =>
    have hm : size9 x ≤ size9 (move9 i.val x) + 1 := by
      cases i using Fin.lastCases with
      | last => exact Nat.le_succ _
      | cast j => exact short_move9 x j
    rw [run,List.length_cons]
    have := ih (move9 i.val x)
    omega

theorem short_travel (g : Key) (w : Path) : len g ≤ len (travel g w) + w.length := by
  induction w generalizing g with
  | nil => simp [travel]
  | cons i w ih =>
    have hm := short_move g i
    rw [List.length_cons]
    change len g ≤ len (travel (move g i) w) + _
    have := ih (move g i)
    omega

theorem run_congr (x y : W) (w : Path) (he : small x = small y) :
    small (run x w) = small (run y w) := by
  induction w generalizing x y with
  | nil => exact he
  | cons i w ih =>
    apply ih
    cases i using Fin.lastCases with
    | last => exact he
    | cast j => simp only [Fin.val_castSucc, small_move, he]

theorem travel_congr (g b : Key) (w : Path) (he : decode g = decode b) :
    decode (travel g w) = decode (travel b w) := by
  induction w generalizing g b with
  | nil => exact he
  | cons i w ih =>
    apply ih (move g i) (move b i)
    rw [decode_move, decode_move, he]

theorem embed_congr (x y : W) (he : small x = small y) : decode (embed x) = decode (embed y) := by
  apply ext_upper
  intro i j h
  obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (h.trans_le (Fin.le_last _)))
  rw [big_entry _ h, big_entry _ h]
  cases j using Fin.lastCases with
  | last => rfl
  | cast j =>
    have hij : i < j := by simpa using h
    have := congrArg (fun z => matrix z i j) he
    rw [small_entry _ hij, small_entry _ hij] at this
    exact this

theorem clear_eq (g : Key) (h : col10 g = 0) : decode g = decode (embed g.x) := by
  have hc : g.v &&& 511 = 0 := UInt64.toNat_inj.mp h
  apply ext_upper
  intro i j hij
  rw [big_entry _ hij, big_entry _ hij]
  exact congrArg val ((clearBits g.x g.v hc).apply i j hij)

theorem embed_le (x : W) : len (embed x) ≤ size9 x := by
  have hc : lastColumn (Word.eval ([] : Word 9) 2) = lastColumn (decode (embed x)) := by
    funext i
    change (1 : SquareMatrix 9 2) i.castSucc (Fin.last 9) = matrix (decode (embed x)) _ _
    rw [big_entry _ (Fin.castSucc_lt_last i), Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
    show 0 = val (bit 0 i.val)
    simp [bit,val]
  have hl := length_le_strip hc
  have he : leading (decode (embed x)) = small x := by
    apply ext_upper
    intro i j hij
    rw [leading, ofUpper_entry _ hij, big_entry _ (by simpa : i.castSucc < j.castSucc),
      small_entry _ hij, Fin.val_castSucc, Fin.val_castSucc]
  unfold len size9
  simpa only [residualBlock, show Word.eval ([] : Word 9) 2 = 1 from rfl, inv_one,
    one_mul, he, List.length_nil, zero_add] using hl

theorem col9_lt (x : W) : col9 x < 256 := UInt64.lt_iff_toNat_lt.mp (last_bound x)
theorem col10_lt (g : Key) : col10 g < 512 := UInt64.lt_iff_toNat_lt.mp (col_bound g.v)

private theorem lookup {n : ℕ} (f : ℕ → Lift) (i : ℕ) (hi : i < n) :
    (Vector.ofFn (n := n) fun j => f j.val).toArray[i]! = f i := by
  let v : Vector Lift n := Vector.ofFn fun j => f j.val
  have h : i < v.toArray.size := by simpa using hi
  change v.toArray[i]! = _
  rw [getElem!_pos v.toArray i h]
  change v[i] = _
  rw [show v = Vector.ofFn (n := n) (fun j => f j.val) from rfl, Vector.getElem_ofFn]

theorem plan9_eq (x : W) : plan9 x = prepare 8 (col9 x) :=
  lookup (prepare 8) _ (col9_lt x)

theorem plan10_eq (g : Key) : plan10 g = prepare 9 (col10 g) :=
  lookup (prepare 9) _ (col10_lt g)

private theorem every_spec {f : ℕ → Bool} {n : ℕ} (h : BinaryBall.every f n = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [BinaryBall.every, Bool.and_eq_true] at h
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hl
    · exact h.1
    exact ih h.2 k hl

private theorem run_col (x y : W) (w : Path) (he : x >>> 56 = y >>> 56) :
    run x w >>> 56 = run y w >>> 56 := by
  induction w generalizing x y with
  | nil => exact he
  | cons i w ih =>
    apply ih
    rw [(elementary i x 0).2.2.1, (elementary i y 0).2.2.1, he]

private theorem travel_col (g b : Key) (w : Path) (he : g.v &&& 511 = b.v &&& 511) :
    (travel g w).v &&& 511 = (travel b w).v &&& 511 := by
  induction w generalizing g b with
  | nil => exact he
  | cons i w ih =>
    apply ih (move g i) (move b i)
    simp only [move]
    rw [(elementary i 0 g.v).2.2.2, (elementary i 0 b.v).2.2.2, he]

theorem clear9 (hv : valid = true) (x : W) :
    run x (plan9 x).down >>> 56 = 0 := by
  have h := every_spec (Bool.and_eq_true_iff.mp hv).1 _ (col9_lt x)
  change (col9 (run ((col9 x).toUInt64 <<< 56) (plan9 x).down) == 0) = true at h
  have he : x >>> 56 = (col9 x).toUInt64 <<< 56 >>> 56 := by
    simp only [col9, Nat.toUInt64, UInt64.ofNat_toNat]
    bv_decide
  rw [run_col _ _ _ he]
  exact UInt64.toNat_inj.mp (beq_iff_eq.mp h)

theorem clear10 (hv : valid = true) (g : Key) :
    col10 (travel g (plan10 g).down) = 0 := by
  have h := every_spec (Bool.and_eq_true_iff.mp hv).2 _ (col10_lt g)
  let b : Key := ⟨0,(col10 g).toUInt64⟩
  change (col10 (travel b (plan10 g).down) == 0) = true at h
  have he : g.v &&& 511 = b.v &&& 511 := by
    simp only [b,col10, Nat.toUInt64, UInt64.ofNat_toNat]
    bv_decide
  rw [col10, travel_col _ _ _ he]
  exact beq_iff_eq.mp h

end UnitriangularModularDiameter.Exact.DoubleSweep
