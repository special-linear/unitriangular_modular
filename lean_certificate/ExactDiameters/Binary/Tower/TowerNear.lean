module

public import ExactDiameters.Binary.WindowTest
public import ExactDiameters.Binary.Tower.TowerBits
meta import BinaryTower
public import ExactDiameters.Results.BinaryTen
public import BinaryNear

/-! # Packed matrices and elementary operations in dimension eleven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Group11 := Unitriangular 10 2

noncomputable def value11 (g : Wide) : Group11 :=
  ofUpper fun i j => val (cell g i.val j.val)

noncomputable def length11 (g : Wide) := wordLength (value11 g)

theorem upper_entry (g : Wide) {i j : Fin 11} (h : i < j) :
    matrix (value11 g) i j = val (cell g i.val j.val) := ofUpper_entry _ h

theorem all_entry (g : Wide) (i j : Fin 11) :
    matrix (value11 g) i j = val (full g i.val j.val) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [upper_entry g h,full,ite_eq_left (show i.val < j.val from h)]
  · simp [matrix_diagonal,full,val]
  · have h' : j.val < i.val := h
    simp [matrix_of_lt _ h,full,not_lt_of_gt h',h'.ne.symm,val]

private theorem rev_val {n : ℕ} (i : Fin (n+1)) : i.rev.val = n - i.val := by
  rw [Fin.val_rev]
  omega

theorem value11_mirror (b : Wide) : matrix (value11 (mirror11 b)) = reflect (matrix (value11 b)) := by
  ext i j
  change _ = matrix (value11 b) j.rev i.rev
  rcases lt_trichotomy i j with h | rfl | h
  · rw [upper_entry _ h, upper_entry _ (by simpa : j.rev < i.rev), (mirrorBits b).apply i j h,
      rev_val, rev_val]
  · rw [matrix_diagonal, matrix_diagonal]
  · rw [matrix_of_lt _ h, matrix_of_lt _ (by simpa)]

theorem value11_inverse (b : Wide) : value11 (inverse11 b) = (value11 b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply ext_upper
  intro i j h
  change (matrix (value11 (inverse11 b)) * matrix (value11 b)) i j = (1 : SquareMatrix 10 2) i j
  rw [Matrix.one_apply_ne h.ne, Matrix.mul_apply]
  have hv := congrArg val ((invBits b).apply i j h)
  simp only [productBit, val_xor, val_and] at hv
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    all_entry, ← add_assoc]
  exact hv

theorem value11_move (b : Wide) (i : Fin 10) : value11 (move11 b i) = X i 1 * value11 b := by
  apply ext_upper
  intro r c h
  rw [upper_entry _ h, (stepBits b i).apply r c h, row_update, upper_entry _ h,
    all_entry b i.succ]
  by_cases hr : r = i.castSucc
  · subst r
    simp [val_xor]
  · have hn : r.val ≠ i.val := fun he => hr (Fin.ext he)
    simp [hn, hr]

@[simp] theorem len_mirror (b : Wide) : length11 (mirror11 b) = length11 b := length_reflect (value11_mirror b)

@[simp] theorem len_inverse (b : Wide) : length11 (inverse11 b) = length11 b := by
  rw [length11, value11_inverse, length_inv]; rfl

theorem canonical (g : Wide) : value11 (dense11 (pack11 g)) = value11 g := by
  apply ext_upper
  intro i j h
  rw [upper_entry _ h,upper_entry _ h,(packBits g).apply i j h]

theorem trim (x v w : W) :
    value11 ⟨x,v &&& 511,w &&& 1023⟩ = value11 ⟨x,v,w⟩ := by
  apply ext_upper
  intro i j h
  rw [upper_entry _ h,upper_entry _ h,(trimBits x v w).apply i j h]

theorem front_eq (g : Wide) : leading (value11 g) = decode (front g) := by
  apply ext_upper
  intro i j hij
  rw [leading,ofUpper_entry _ hij,upper_entry _ (by simpa : i.castSucc < j.castSucc),big_entry _ hij]
  simp [cell, j.isLt.ne]

theorem last_lt_size (g : Wide) : last g < 1024 :=
  UInt64.lt_iff_toNat_lt.mp (last_lt g.w)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Column paths, projection and reflection of the top square -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 1500000

theorem single_back (g : Wide) (i : Fin 10) : move11 (move11 g i) i = g := by
  cases i using Fin.lastCases with
  | last =>
    have hw := row_twice (Fin.last 9) g.w
    change addRow 9 (addRow 9 g.w) = g.w at hw
    simp [move11,hw,move9]
  | cast j =>
    obtain ⟨hx,hv,_⟩ := elementary j g.x g.v
    have hw : addRow j.val (addRow j.val g.w) = g.w := row_twice j.castSucc g.w
    simp [move11, hx, hv, j.isLt, hw]

theorem walk_append (g : Wide) (w u : Route) :
    walk g (w ++ u) = walk (walk g w) u := List.foldl_append

theorem walk_back (g : Wide) (w : Route) : walk (walk g w) w.reverse = g := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,walk_append]
    change move11 (walk (walk (move11 g i) w) w.reverse) i = g
    rw [ih,single_back]

theorem short_step (g : Wide) (i : Fin 10) : length11 g ≤ length11 (move11 g i) + 1 := by
  have ht := length_mul (X i 1) (value11 (move11 g i))
  rw [← value11_move, single_back] at ht
  have hl : wordLength (X (m := 2) i 1) ≤ 1 :=
    (wordLength_le_iff _ _).mpr ⟨[(i,1)], by change X _ _ * 1 = _; rw [mul_one]; rfl, le_rfl⟩
  unfold length11
  omega

theorem short_walk (g : Wide) (w : Route) : length11 g ≤ length11 (walk g w) + w.length := by
  induction w generalizing g with
  | nil => simp [walk]
  | cons i w ih =>
    have hm := short_step g i
    rw [List.length_cons]
    change length11 g ≤ length11 (walk (move11 g i) w) + _
    have := ih (move11 g i)
    omega

theorem walk_congr (g b : Wide) (w : Route) (he : value11 g = value11 b) :
    value11 (walk g w) = value11 (walk b w) := by
  induction w generalizing g b with
  | nil => exact he
  | cons i w ih =>
    apply ih (move11 g i) (move11 b i)
    rw [value11_move,value11_move,he]

theorem above_congr {b g : Key} (he : decode b = decode g) (w : W) :
    value11 (above b w) = value11 (above g w) := by
  apply ext_upper
  intro i j h
  obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (h.trans_le (Fin.le_last _)))
  rw [upper_entry _ h,upper_entry _ h]
  cases j using Fin.lastCases with
  | last => rfl
  | cast j =>
    have hij : i < j := by simpa using h
    have := congrArg (fun z => matrix z i j) he
    rw [big_entry _ hij,big_entry _ hij] at this
    simp only [cell,Fin.val_castSucc,beq_eq_false_iff_ne.mpr j.isLt.ne,Bool.false_eq_true,ite_false]
    exact this

theorem base_le (b : Key) : length11 (above b 0) ≤ len b := by
  have hc : lastColumn (Word.eval ([] : Word 10) 2) = lastColumn (value11 (above b 0)) := by
    funext i
    change (1 : SquareMatrix 10 2) i.castSucc (Fin.last 10) = matrix (value11 (above b 0)) _ _
    rw [upper_entry _ (Fin.castSucc_lt_last i), Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
    show 0 = val (bit 0 i.val)
    simp [bit,val]
  have hl := length_le_strip hc
  have he : leading (value11 (above b 0)) = decode b := front_eq _
  unfold length11 len
  simpa only [residualBlock,show Word.eval ([] : Word 10) 2 = 1 from rfl,inv_one,
    one_mul,he,List.length_nil,zero_add] using hl

theorem walk_front (g : Wide) (w : Route) :
    front (walk g w) = travel (front g) (restrict w) := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    change front (walk (move11 g i) w) = _
    rw [ih]
    by_cases hi : i.val < 9
    · simp [front,move11,hi,restrict,travel,move]
    have hi' : i.val = 9 := by omega
    simp [front,move11,hi',move9,restrict]

theorem walk_last (g b : Wide) (w : Route) (h : g.w = b.w) :
    (walk g w).w = (walk b w).w := by
  induction w generalizing g b with
  | nil => exact h
  | cons i w ih => exact ih _ _ (congrArg (addRow i.val) h)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Validity of the compiled column actions and the resulting length bound -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000

theorem audited : ∀ i : Fin 1024, plansExact i.val = true := by native_decide

theorem spec {i : ℕ} (hi : i < 1024) :
    (((exactOn (restrict (descend i)) = true ∧
        exactOn (restrict (descend i).reverse) = true) ∧
       (walk ⟨0,0,i.toUInt64⟩ (descend i)).w = 0) ∧
      (walk ⟨0,0,0⟩ (descend i).reverse).w = i.toUInt64) ∧
      (descend i).length ≤ 19 := by
  simpa only [plansExact,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using audited ⟨i,hi⟩

private theorem lookup {n : ℕ} {α : Type} [Inhabited α]
    (f : ℕ → α) (i : ℕ) (hi : i < n) :
    (Vector.ofFn (n := n) fun j => f j.val).toArray[i]! = f i := by
  simp [getElem!_pos,hi]

theorem plan_eq (g : Wide) : at11 g = build (last g) := lookup build _ (last_lt_size g)

private theorem travel_v (x y v : W) (w : Path) :
    (travel ⟨x,v⟩ w).v = (travel ⟨y,v⟩ w).v := by
  induction w generalizing x y v with
  | nil => rfl
  | cons i w ih => exact ih (move9 i.val x) (move9 i.val y) (moveCol i.val v)

theorem action (w : Route) (h : exactOn (restrict w) = true) (b : Key) :
    decode ((compile10 w).act b) = decode (travel b (restrict w)) := by
  let c : Key := ⟨b.x,(col10 b).toUInt64⟩
  have he : decode c = decode b := by
    apply key_congr
    simp [c,col10,same,Nat.toUInt64,UInt64.and_assoc]
  rw [← travel_congr _ _ _ he]
  suffices hh : (compile10 w).act b = travel c (restrict w) from congrArg decode hh
  simp only [Map10.act,compile10,compile_act h]
  rw [lookup (fun i => (travel ⟨0,i.toUInt64⟩ (restrict w)).v) _ (col10_lt b)]
  rw [travel_v 0 b.x]
  change Key.mk (run c.x (restrict w)) (travel c (restrict w)).v = _
  rw [← travel_x]

theorem agree (g : Wide) (w : Route) (h : exactOn (restrict w) = true)
    {x : W} (hx : (walk g w).w = x) :
    value11 (above ((compile10 w).act (front g)) x) = value11 (walk g w) := by
  have he : decode ((compile10 w).act (front g)) = decode (front (walk g w)) := by
    rw [action _ h,walk_front]
  rw [above_congr he,← hx]
  rfl

theorem up {i : ℕ} (hi : i < 1024) (b : Key) :
    value11 (lift11 (build i) b) = value11 (walk (above b 0) (descend i).reverse) :=
  agree (above b 0) _ (spec hi).1.1.1.2
    ((walk_last (above b 0) ⟨0,0,0⟩ _ rfl).trans (spec hi).1.2)

theorem down (g : Wide) :
    value11 (above ((at11 g).down.act (front g)) 0) = value11 (walk g (descend (last g))) := by
  let b := Wide.mk g.x (g.v &&& 511) (g.w &&& 1023)
  have he : value11 b = value11 g := trim _ _ _
  have hf : decode (front b) = decode (front g) := by rw [← front_eq,← front_eq,he]
  have hc : b.w = (last g).toUInt64 := by simp [b,last,Nat.toUInt64]
  have hw : (walk b (descend (last g))).w = 0 :=
    (walk_last _ ⟨0,0,(last g).toUInt64⟩ _ hc).trans (spec (last_lt_size g)).1.1.2
  rw [← walk_congr _ _ _ he,plan_eq]
  have ha := (spec (last_lt_size g)).1.1.1.1
  have hh := agree b _ ha hw
  have hb : decode ((compile10 (descend (last g))).act (front b)) =
      decode ((compile10 (descend (last g))).act (front g)) := by
    rw [action _ ha,action _ ha]
    exact travel_congr _ _ _ hf
  exact (above_congr hb 0).symm.trans hh

theorem recover (g : Wide) :
    value11 (lift11 (build (last g)) ((at11 g).down.act (front g))) = value11 g := by
  rw [up (last_lt_size _),walk_congr _ _ _ (down g),walk_back]

theorem reduction11 (g : Wide) :
    length11 g ≤ len ((at11 g).down.act (front g)) + (at11 g).cost := by
  have hm := base_le ((at11 g).down.act (front g))
  unfold length11 at hm
  rw [down] at hm
  have hh : (at11 g).cost = (descend (last g)).length := by rw [plan_eq]; rfl
  rw [hh]
  exact (short_walk _ _).trans (Nat.add_le_add_right hm _)

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Completeness of the binary coordinates and recovery of the column-order keys -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def indexBit (r c : Fin 11) := c.val * (c.val-1) / 2 + r.val

private theorem bit_cast (k i : ℕ) (hk : k < 2 ^ 55) (hi : i < 55) :
    bit k.toUInt64 i = k.testBit i := by
  have h₁ : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have h₂ : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  apply Bool.eq_iff_iff.mpr
  rw [bit, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one,
    UInt64.toNat_shiftRight, h₁, h₂, Nat.mod_eq_of_lt (by omega : i < 64),
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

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

theorem key_exists (g : Group11) : ∃ b : Wide, value11 b = g := by
  classical
  let f (t : ℕ) := decide (∃ i j : Fin 11, i < j ∧ indexBit i j = t ∧ matrix g i j = 1)
  obtain ⟨k,hl,hk⟩ := bits 55 f
  refine ⟨dense11 k.toUInt64, ext_upper ?_⟩
  intro i j hij
  have hpos := (by native_decide : ∀ i j : Fin 11, i < j → indexBit i j < 55) i j hij
  have hinj : ∀ i j r c : Fin 11, i < j → r < c → indexBit r c = indexBit i j → r = i ∧ c = j := by
    native_decide
  have he : f (indexBit i j) = true ↔ matrix g i j = 1 := by
    unfold f
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨r,c,h,he,hm⟩
      obtain ⟨rfl,rfl⟩ := hinj i j r c hij h he
      exact hm
    exact fun h => ⟨i,j,hij,rfl,h⟩
  rw [upper_entry _ hij, (denseBits k.toUInt64).apply i j hij]
  change val (bit k.toUInt64 (indexBit i j)) = _
  rw [bit_cast k _ hl hpos, hk _ hpos, val]
  simp only [he]
  exact bit_of _

theorem key_read (k : ℕ) (hk : k < 2 ^ 55) :
    value11 (dense11 k.toUInt64) = ofKey 10 2 k := by
  apply ext_upper
  intro i j hij
  rw [upper_entry _ hij,ofKey,ofUpper_entry _ hij,(denseBits k.toUInt64).apply i j hij]
  have hp := (by native_decide : ∀ i j : Fin 11, i < j → indexBit i j < 55) i j hij
  have he := (by decide : ∀ i j : Fin 11, indexBit i j = j.val.choose 2 + i.val) i j
  change val (bit k.toUInt64 (indexBit i j)) = _
  rw [bit_cast k _ hk hp,he,Nat.testBit_eq_decide_div_mod_eq]
  generalize k / 2 ^ (j.val.choose 2 + i.val) = t
  apply ZMod.val_injective
  simp only [ZMod.val_natCast]
  rcases Nat.mod_two_eq_zero_or_one t with h|h <;> rw [h] <;> decide

private theorem cast_eq (x : ZMod 2) : ZMod.castHom (dvd_refl 2) (ZMod 2) x = x := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x with rfl | rfl
  · exact map_zero _
  · exact map_one _

theorem parity_length11 (g : Wide) : val (parity11 g) = (length11 g : ZMod 2) := by
  rw [length11, ← parity_length (dvd_refl 2), parity, cast_eq]
  have he (i : Fin 10) : firstSuperdiagonal (value11 g) i =
      val (cell g i.val (i.val+1)) := upper_entry g (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  simp only [parity11, shade, val_xor, he, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc]
  rfl

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Short-word and exceptional-orbit checks in size eleven -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

variable {a : ByteArray} {g : Wide} {keys : List ℕ} {budget depth : ℕ}

theorem upper10 (g : Key) : len g ≤ 53 :=
  diameter_le_iff.mp upper_10_mod_2 (decode g)

theorem low_sound (ha : labels a = true) (h : low a g budget depth = true) :
    length11 g ≤ budget := by
  apply (reduction11 g).trans
  simp only [low,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hl,hh⟩
  · exact (Nat.add_le_add_right (upper10 _) _).trans h
  have := solves_sound ha hh
  omega

theorem test11_sound (ha : labels a = true) (h : test11 a g budget depth = true) :
    length11 g ≤ budget := by
  simp only [test11, Bool.or_eq_true] at h
  rcases h with (h|h)|(h|h)
  · exact low_sound ha h
  · rw [← len_mirror]; exact low_sound ha h
  · rw [← len_inverse]; exact low_sound ha h
  · rw [← len_inverse, ← len_mirror]; exact low_sound ha h

theorem near_sound (ha : labels a = true) (h : near a g budget depth = true) :
    length11 g ≤ budget := by
  induction depth generalizing g budget with
  | zero => exact test11_sound ha h
  | succ depth ih =>
    rw [near, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    rcases h with h | ⟨hb,h | h⟩
    · exact test11_sound ha h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := short_step g i
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have := short_step (mirror11 g) i
      rw [← len_mirror]
      omega

def Listed (keys : List ℕ) (g : Wide) :=
  ∃ k ∈ keys, Represents (value11 g) (ofKey 10 2 k)

theorem listed_mirror (h : Listed keys (mirror11 g)) : Listed keys g := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,h.of_reflect (value11_mirror _)⟩

theorem listed_inverse (h : Listed keys (inverse11 g)) : Listed keys g := by
  obtain ⟨k,hk,h⟩ := h
  rw [value11_inverse] at h
  exact ⟨k,hk,h.of_inv⟩

theorem recorded_sound (h : recorded keys g = true) : Listed keys g := by
  simp only [recorded,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  refine ⟨_,h.2,?_⟩
  rw [← key_read _ h.1,Nat.toUInt64,UInt64.ofNat_toNat,canonical]
  refine ⟨_,1,Or.inl rfl,?_⟩
  have ht : signDiagonal 2 (1 : Fin 10 → ℤˣ) = 1 := by
    ext i j
    simp [signDiagonal,Matrix.diagonal_apply,Matrix.one_apply]
  rw [ht,one_mul,mul_one]

theorem known_sound (h : known keys g = true) : Listed keys g := by
  simp only [known,Bool.or_eq_true] at h
  rcases h with (h|h)|(h|h)
  · exact recorded_sound h
  · exact listed_mirror (recorded_sound h)
  · exact listed_inverse (recorded_sound h)
  · exact listed_inverse (listed_mirror (recorded_sound h))

/-- Only the successful path is needed for an upper bound. In particular,
soundness does not require the search to visit all orders of the letters. -/
theorem prefixSearch_sound {test : Wide → ℕ → Bool} {blocked : W}
    (ht : ∀ {x k}, test x k = true → length11 x ≤ k)
    (h : prefixSearch test g budget blocked depth = true) :
    length11 g ≤ budget := by
  induction depth generalizing g budget blocked with
  | zero => exact ht h
  | succ depth ih =>
    rw [prefixSearch, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb,hs⟩ := h
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hs
    have hh := ih (Bool.and_eq_true_iff.mp hi).2
    have hm := short_step g i
    omega

theorem endSearch_sound {width : ℕ} (ha : labels a = true)
    (h : endSearch a g budget width depth = true) :
    length11 g ≤ budget := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  refine prefixSearch_sound ?_ hj
  intro x k hx
  rw [← len_mirror]
  refine prefixSearch_sound ?_ hx
  exact fun h => test11_sound ha h

theorem longerChecks_sound (ha : labels a = true) (h : longerChecks a g budget = true) :
    length11 g ≤ budget := by
  obtain ⟨_,_,ht⟩ := List.any_eq_true.mp h
  exact endSearch_sound ha ht

theorem finish11_sound (ha : labels a = true) (h : finish11 a keys g = true)
    (hg : 65 ≤ length11 g) : Listed keys g := by
  simp only [finish11,Bool.or_eq_true] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · have := test11_sound ha h; omega
  · have := test11_sound ha h; omega
  · have := near_sound ha h; omega
  · have := endSearch_sound ha h; omega
  · exact known_sound h
  · have := longerChecks_sound ha h; omega

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end
