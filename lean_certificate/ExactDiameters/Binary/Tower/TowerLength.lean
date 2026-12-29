module

public import ExactDiameters.Binary.Tower.TowerShiftBits
public import ExactDiameters.Binary.Tower.TowerNear
public import ExactDiameters.Binary.WindowCover

/-! # Recovering both end columns of a two-sided lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem product_col11 (b g : Wide) (i : Fin 10) :
    matrix (value11 b * value11 g) i.castSucc (Fin.last 10) =
      val (bit (turn11 b g.w) i.val) := by
  change (matrix (value11 b) * matrix (value11 g)) i.castSucc (Fin.last 10) = _
  rw [Matrix.mul_apply]
  have hi : ∀ i : Fin 10, i.val ∈ [0,1,2,3,4,5,6,7,8,9] := by decide
  rw [turn_bits11 b g _ (hi i)]
  simp only [productBit,val_xor,val_and,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,all_entry,← add_assoc]
  rfl

theorem product_col10 (b g : Key) (i : Fin 9) :
    matrix (decode b * decode g) i.castSucc (Fin.last 9) =
      val (bit (turn10 b g.v) i.val) := by
  change (matrix (decode b) * matrix (decode g)) i.castSucc (Fin.last 9) = _
  rw [Matrix.mul_apply]
  have hi : ∀ i : Fin 9, i.val ∈ [0,1,2,3,4,5,6,7,8] := by decide
  rw [turn_bits10 b g _ (hi i)]
  simp only [dot,val_xor,val_and,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,full_entry,← add_assoc]
  rfl

theorem col_code11 {x y : W} (h : ∀ i : Fin 10, val (bit x i.val) = val (bit y i.val)) :
    x &&& 1023 = y &&& 1023 := by
  apply bit_eq11
  intro i hi
  have hl : i < 10 := by
    rwa [show [0,1,2,3,4,5,6,7,8,9] = List.range 10 by decide,List.mem_range] at hi
  exact val_inj (h ⟨i,hl⟩)

theorem col_code10 {x y : W} (h : ∀ i : Fin 9, val (bit x i.val) = val (bit y i.val)) :
    x &&& 511 = y &&& 511 := by
  apply bit_eq10
  intro i hi
  have hl : i < 9 := by
    rwa [show [0,1,2,3,4,5,6,7,8] = List.range 9 by decide,List.mem_range] at hi
  exact val_inj (h ⟨i,hl⟩)

theorem final11 (b : Wide) (i : Fin 10) :
    matrix (value11 b) i.castSucc (Fin.last 10) = val (bit b.w i.val) :=
  upper_entry b (Fin.castSucc_lt_last _)

theorem final10 (b : Key) (i : Fin 9) :
    matrix (decode b) i.castSucc (Fin.last 9) = val (bit b.v i.val) :=
  big_entry b (Fin.castSucc_lt_last _)

theorem product_last11 {b g a : Wide} (h : value11 a = value11 b * value11 g) :
    a.w &&& 1023 = turn11 b g.w := by
  have he : a.w &&& 1023 = turn11 b g.w &&& 1023 := col_code11 fun i => by
    rw [← final11, h, product_col11]
  exact he.trans (mask11 _ _ _ _)

theorem product_last10 {b g a : Key} (h : decode a = decode b * decode g) :
    a.v &&& 511 = turn10 b g.v := by
  have he : a.v &&& 511 = turn10 b g.v &&& 511 := col_code10 fun i => by
    rw [← final10, h, product_col10]
  exact he.trans (mask10 _ _ _)

theorem same_column11 {g b : Wide} (h : value11 g = value11 b) :
    last g = last b := by
  have e : g.w &&& 1023 = b.w &&& 1023 := col_code11 fun i => by rw [← final11,← final11,h]
  exact congrArg UInt64.toNat e

theorem same_column10 {g b : Key} (h : decode g = decode b) :
    col10 g = col10 b := by
  have e : g.v &&& 511 = b.v &&& 511 := col_code10 fun i => by rw [← final10,← final10,h]
  exact congrArg UInt64.toNat e

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## The group elements represented by column paths -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 1500000

theorem neutral11 : value11 ⟨0,0,0⟩ = 1 := by
  apply ext_upper
  intro i j h
  rw [upper_entry _ h]
  change _ = (1 : SquareMatrix 10 2) i j
  rw [Matrix.one_apply_ne h.ne]
  simp [cell,front,entry,bit,val]

theorem neutral10 : decode ⟨0,0⟩ = 1 := by
  apply ext_upper
  intro i j h
  rw [big_entry _ h]
  change _ = (1 : SquareMatrix 9 2) i j
  rw [Matrix.one_apply_ne h.ne]
  simp [entry,bit,val]

noncomputable def element11 (w : Route) := value11 (walk ⟨0,0,0⟩ w)
noncomputable def element10 (w : Path) := decode (travel ⟨0,0⟩ w)

theorem walk_mul (g : Wide) (w : Route) :
    value11 (walk g w) = element11 w * value11 g := by
  unfold element11
  induction w using List.reverseRecOn with
  | nil => simp [walk,neutral11]
  | append_singleton w i ih =>
    rw [walk_append,walk_append]
    change value11 (move11 _ i) = value11 (move11 _ i) * _
    rw [value11_move,value11_move,ih,mul_assoc]

theorem travel_mul (g : Key) (w : Path) :
    decode (travel g w) = element10 w * decode g := by
  unfold element10
  have ha (b : Key) (u : Path) (i : Fin 9) :
      travel b (u ++ [i]) = move (travel b u) i := by
    rw [travel,List.foldl_append]; rfl
  induction w using List.reverseRecOn with
  | nil => simp [travel,neutral10]
  | append_singleton w i ih =>
    rw [ha,ha,decode_move,decode_move,ih,mul_assoc]

theorem reverse11 (w : Route) : element11 w.reverse = (element11 w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [show element11 w = value11 (walk ⟨0,0,0⟩ w) from rfl,← walk_mul,walk_back,neutral11]

theorem reverse10 (w : Path) : element10 w.reverse = (element10 w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [show element10 w = decode (travel ⟨0,0⟩ w) from rfl,← travel_mul,travel_back,neutral10]

noncomputable def factor11 (i : ℕ) := element11 (descend i).reverse
noncomputable def factor10 (i : ℕ) := element10 (prepare 9 i).up

theorem factor11_eq {i : ℕ} (hi : i < 1024) :
    factor11 i = value11 (lift11 (build i) ⟨0,0⟩) := by
  rw [up hi]; rfl

theorem factor10_eq {i : ℕ} (hi : i < 512) : factor10 i = decode (lift (guide 9 i) 0) := by
  rw [guide10_up hi]; rfl

theorem inv_embed11 (b : Key) :
    value11 (above (inverse b) 0) = (value11 (above b 0))⁻¹ := by
  rw [← value11_inverse]
  simp [inverse11,above,front,applyCol,columns]

theorem inv_embed10 (b : W) :
    decode (embed (inverse9 b)) = (decode (embed b))⁻¹ := by
  rw [← decode_inverse]
  simp [inverse,embed,applyCol,columns]

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Factoring a binary matrix between two column words -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000

theorem trim_end (b : Key) (x : W) :
    value11 (above b (x &&& 1023)) = value11 (above b x) := by
  have h : decode ⟨b.x,b.v &&& 511⟩ = decode b := by
    apply key_congr
    simp [same,UInt64.and_assoc]
  exact (above_congr h _).symm.trans (trim _ _ _)

theorem apply11_eq {i : ℕ} (hi : i < 1024) (g : Wide) :
    value11 (apply11 (build i) g) = factor11 i * value11 g := by
  let w := (descend i).reverse
  have hv : value11 (walk g w) = value11 (lift11 (build i) ⟨0,0⟩) * value11 g := by
    rw [walk_mul,← factor11_eq hi]; rfl
  have hx := product_last11 hv
  change value11 (above ((compile10 w).act (front g))
    (turn11 (lift11 (build i) ⟨0,0⟩) g.w)) = _
  rw [← hx,trim_end,agree g w (spec hi).1.1.1.2 rfl,walk_mul]
  rfl

theorem apply10_eq {i : ℕ} (hi : i < 512) (g : Key) :
    decode (apply10 (guide 9 i) g) = factor10 i * decode g := by
  let w := (prepare 9 i).up
  have hv : decode (travel g w) = decode (lift (guide 9 i) 0) * decode g := by
    rw [travel_mul,← factor10_eq hi]; rfl
  have hx := product_last10 hv
  have he : (guide 9 i).up.act g.x = (travel g w).x := by
    have hh := congrArg Key.x (guide10_up hi g.x)
    rw [travel_x] at hh
    rw [travel_x]
    exact hh
  rw [← show decode (travel g w) = factor10 i * decode g from travel_mul _ _]
  apply key_congr
  simp [same,apply10,he,← hx,UInt64.and_assoc]

theorem origin11_eq {j : ℕ} (hj : j < 1024) (b : Key) :
    value11 (origin11 (build j) b) = value11 (above b 0) * (factor11 j)⁻¹ := by
  rw [origin11,value11_inverse,up hj,walk_mul,inv_embed11,mul_inv_rev,inv_inv]
  rfl

theorem origin10_eq {j : ℕ} (hj : j < 512) (b : W) :
    decode (origin10 (guide 9 j) b) = decode (embed b) * (factor10 j)⁻¹ := by
  rw [origin10,decode_inverse,guide10_up hj,travel_mul,inv_embed10,mul_inv_rev,inv_inv]
  rfl

def sandwich11 (i j : ℕ) (b : Key) := apply11 (build i) (origin11 (build j) b)
def sandwich10 (i j : ℕ) (b : W) := apply10 (guide 9 i) (origin10 (guide 9 j) b)

theorem sandwich11_eq {i j : ℕ} (hi : i < 1024) (hj : j < 1024) (b : Key) :
    value11 (sandwich11 i j b) = factor11 i * value11 (above b 0) * (factor11 j)⁻¹ := by
  rw [sandwich11,apply11_eq hi,origin11_eq hj,mul_assoc]

theorem sandwich10_eq {i j : ℕ} (hi : i < 512) (hj : j < 512) (b : W) :
    decode (sandwich10 i j b) = factor10 i * decode (embed b) * (factor10 j)⁻¹ := by
  rw [sandwich10,apply10_eq hi,origin10_eq hj,mul_assoc]

theorem sandwich11_inv {i j : ℕ} (hi : i < 1024) (hj : j < 1024) (b : Key) :
    value11 (sandwich11 j i (inverse b)) = (value11 (sandwich11 i j b))⁻¹ := by
  rw [sandwich11_eq hi hj,sandwich11_eq hj hi,inv_embed11,mul_inv_rev,mul_inv_rev,
    inv_inv,mul_assoc]

theorem sandwich10_inv {i j : ℕ} (hi : i < 512) (hj : j < 512) (b : W) :
    decode (sandwich10 j i (inverse9 b)) = (decode (sandwich10 i j b))⁻¹ := by
  rw [sandwich10_eq hi hj,sandwich10_eq hj hi,inv_embed10,mul_inv_rev,mul_inv_rev,
    inv_inv,mul_assoc]

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Existence of a middle factor for each prescribed right column -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem right11 (g : Wide) {j : ℕ} (hj : j < 1024) :
    ∃ b : Key, ∃ i < 1024, i = (turn11 g j.toUInt64).toNat ∧
      value11 (sandwich11 i j b) = value11 g := by
  obtain ⟨x,hx⟩ := key_exists (value11 g * factor11 j)
  let b := (at11 x).down.act (front x)
  have he : value11 x = value11 g * value11 (lift11 (build j) ⟨0,0⟩) := by
    rwa [← factor11_eq hj]
  have hw := product_last11 he
  rw [show (lift11 (build j) ⟨0,0⟩).w = j.toUInt64 from rfl] at hw
  refine ⟨b,last x,last_lt_size _,congrArg UInt64.toNat hw,?_⟩
  have hh : factor11 (last x) * value11 (above b 0) = value11 x := by
    have hr := recover x
    rw [up (last_lt_size _),walk_mul] at hr
    exact hr
  rw [sandwich11_eq (last_lt_size _) hj,hh,hx,mul_inv_cancel_right]

theorem right10 (g : Key) {j : ℕ} (hj : j < 512) :
    ∃ b : W, ∃ i < 512, i = (turn10 g j.toUInt64).toNat ∧
      decode (sandwich10 i j b) = decode g := by
  obtain ⟨x,hx⟩ := DoubleSweep.key_exists (decode g * factor10 j)
  let b := run x.x (plan10 x).down
  have he : decode x = decode g * decode (lift (guide 9 j) 0) := by
    rwa [← factor10_eq hj]
  have hw := product_last10 he
  rw [show (lift (guide 9 j) 0).v = j.toUInt64 from rfl] at hw
  refine ⟨b,col10 x,col10_lt _,congrArg UInt64.toNat hw,?_⟩
  have hh : factor10 (col10 x) * decode (embed b) = decode x := by
    have hr := recover10 x
    rw [guide10_up (col10_lt _),travel_mul] at hr
    exact hr
  rw [sandwich10_eq (col10_lt _) hj,hh,hx,mul_inv_cancel_right]

variable {i j t : ℕ}

theorem exact11 (hi : i < 1024) : table11.toArray[i]! = build i := by
  simp [table11,getElem!_pos,hi]

theorem exact10 (hi : i < 512) : table10.toArray[i]! = guide 9 i := by
  simp [table10,getElem!_pos,hi]

theorem shifts11 (p : Plan) (hm : p ∈ table11.toList) :
    ∃ j < 1024, p = build j := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
  have hl : j < 1024 := by simpa using hj
  exact ⟨j,hl,he.symm.trans (by simp [table11])⟩

theorem shifts10 (p : Guide) (hm : p ∈ table10.toList) :
    ∃ j < 512, p = guide 9 j := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
  have hl : j < 512 := by simpa using hj
  exact ⟨j,hl,he.symm.trans (by simp [table10])⟩

theorem both11 {f : Wide → Bool} {b : Key} (hi : i < 1024) (hj : j < 1024)
    (ht : (build i).cost + (build j).cost = t)
    (hle : (build j).cost ≤ (build i).cost)
    (h : combine11 (splits11 t) f b = true) : f (sandwich11 i j b) = true := by
  have mem {v : ℕ} (hv : v < 1024) : build v ∈ table11.toList := by
    apply List.mem_iff_getElem.mpr
    exact ⟨v, by simpa using hv, by simp [table11]⟩
  have hm : build j ∈ first11 (t/2) :=
    List.mem_filter.mpr ⟨mem hj,decide_eq_true (by omega)⟩
  simp only [combine11,splits11,List.all_map,Function.comp_def] at h
  have hy := List.all_eq_true.mp h (build j) hm
  have hmem : build i ∈ table11.toList.filter
      (fun r => r.cost + (build j).cost == t) :=
    List.mem_filter.mpr ⟨mem hi,beq_iff_eq.mpr ht⟩
  exact List.all_eq_true.mp hy (build i) hmem

theorem both10 {f : Key → Bool} {b : W} (hi : i < 512) (hj : j < 512)
    (ht : (guide 9 i).cost + (guide 9 j).cost = t)
    (hle : (guide 9 j).cost ≤ (guide 9 i).cost)
    (h : combine10 (splits10 t) f b = true) : f (sandwich10 i j b) = true := by
  have mem {v : ℕ} (hv : v < 512) : guide 9 v ∈ table10.toList := by
    apply List.mem_iff_getElem.mpr
    exact ⟨v, by simpa using hv, by simp [table10]⟩
  have hm : guide 9 j ∈ first10 (t/2) :=
    List.mem_filter.mpr ⟨mem hj,decide_eq_true (by omega)⟩
  simp only [combine10,splits10,List.all_map,Function.comp_def] at h
  have hy := List.all_eq_true.mp h (guide 9 j) hm
  have hmem : guide 9 i ∈ table10.toList.filter
      (fun r => r.cost + (guide 9 j).cost == t) :=
    List.mem_filter.mpr ⟨mem hi,beq_iff_eq.mpr ht⟩
  exact List.all_eq_true.mp hy (guide 9 i) hmem

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Budget and parity for two-sided reductions -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

set_option maxHeartbeats 1500000

theorem parity_product {d : ℕ} (a b : Unitriangular d 2) :
    (wordLength (a*b) : ZMod 2) = wordLength a + (wordLength b : ZMod 2) := by
  obtain ⟨w,rfl,hw⟩ := shortest_word a
  obtain ⟨v,rfl,hv⟩ := shortest_word b
  rw [← hw,← hv,← Word.eval_append,← parity_length (dvd_refl 2),parity_eval,
    List.length_append,Nat.cast_add]

theorem letter_length {d : ℕ} (i : Fin d) : wordLength (X (m := 2) i 1) ≤ 1 :=
  (wordLength_le_iff _ _).mpr ⟨[(i,1)], by change X _ _ * 1 = _; rw [mul_one]; rfl, le_rfl⟩

theorem letter_parity {d : ℕ} (i : Fin d) : (wordLength (X (m := 2) i 1) : ZMod 2) = 1 := by
  have he : Word.eval [(i,1)] 2 = X i 1 := by change X _ _ * 1 = _; rw [mul_one]; rfl
  rw [← parity_length (dvd_refl 2),← he,parity_eval]
  rfl

theorem empty_length {d : ℕ} : wordLength (1 : Unitriangular d 2) = 0 :=
  Nat.eq_zero_of_le_zero (length_le_of_eval (w := []) rfl)

theorem walk_length (w : Route) :
    wordLength (element11 w) ≤ w.length ∧ (wordLength (element11 w) : ZMod 2) = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [element11,walk,neutral11,empty_length]
  | append_singleton w i ih =>
    have he : element11 (w ++ [i]) = X i 1 * element11 w := by
      unfold element11; rw [walk_append]; exact value11_move _ _
    rw [he,List.length_append,List.length_singleton]
    constructor
    · have h := length_mul (X i 1) (element11 w)
      have := letter_length i
      omega
    rw [parity_product,letter_parity,ih.2,Nat.cast_add,Nat.cast_one,add_comm]

theorem travel_length (w : Path) :
    wordLength (element10 w) ≤ w.length ∧ (wordLength (element10 w) : ZMod 2) = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [element10,travel,neutral10,empty_length]
  | append_singleton w i ih =>
    have he : element10 (w ++ [i]) = X i 1 * element10 w := by
      unfold element10; rw [travel_append]; exact decode_move _ _
    rw [he,List.length_append,List.length_singleton]
    constructor
    · have h := length_mul (X i 1) (element10 w)
      have := letter_length i
      omega
    rw [parity_product,letter_parity,ih.2,Nat.cast_add,Nat.cast_one,add_comm]

theorem budget11 {i j : ℕ} (hi : i < 1024) (hj : j < 1024) (b : Key) :
    length11 (sandwich11 i j b) ≤ len b + ((build i).cost + (build j).cost) ∧
    (length11 (sandwich11 i j b) : ZMod 2) = ↑(len b + ((build i).cost + (build j).cost)) := by
  have h (r : ℕ) : wordLength (factor11 r) ≤ (build r).cost ∧
      (wordLength (factor11 r) : ZMod 2) = (build r).cost := by
    simpa only [factor11,build,List.length_reverse] using walk_length (descend r).reverse
  have hp : (wordLength (value11 (above b 0)) : ZMod 2) = len b := by
    change (length11 (above b 0) : ZMod 2) = len b
    rw [← parity_length11,← shade_len]
    simp [parity11,above,front,bit]
  rw [length11,sandwich11_eq hi hj]
  constructor
  · have hh := length_mul (factor11 i * value11 (above b 0)) (factor11 j)⁻¹
    rw [length_inv] at hh
    have := length_mul (factor11 i) (value11 (above b 0))
    have hi' := (h i).1
    have hj' := (h j).1
    have hb : wordLength (value11 (above b 0)) ≤ len b := base_le b
    omega
  rw [parity_product,parity_product,length_inv,hp,(h i).2,(h j).2,Nat.cast_add,Nat.cast_add]
  ac_rfl

theorem budget10 {i j : ℕ} (hi : i < 512) (hj : j < 512) (b : W) :
    len (sandwich10 i j b) ≤ size9 b + ((guide 9 i).cost + (guide 9 j).cost) ∧
    (len (sandwich10 i j b) : ZMod 2) = ↑(size9 b + ((guide 9 i).cost + (guide 9 j).cost)) := by
  have h (r : ℕ) : wordLength (factor10 r) ≤ (guide 9 r).cost ∧
      (wordLength (factor10 r) : ZMod 2) = (guide 9 r).cost := by
    simpa only [factor10,guide,prepare,List.length_reverse] using travel_length (prepare 9 r).up
  have hp : (wordLength (decode (embed b)) : ZMod 2) = size9 b :=
    (shade_len (embed b)).symm.trans (shade_size9 b)
  rw [len,sandwich10_eq hi hj]
  constructor
  · have hh := length_mul (factor10 i * decode (embed b)) (factor10 j)⁻¹
    rw [length_inv] at hh
    have := length_mul (factor10 i) (decode (embed b))
    have hi' := (h i).1
    have hj' := (h j).1
    have hb : wordLength (decode (embed b)) ≤ size9 b := embed_le b
    omega
  rw [parity_product,parity_product,length_inv,hp,(h i).2,(h j).2,Nat.cast_add,Nat.cast_add]
  ac_rfl

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end
