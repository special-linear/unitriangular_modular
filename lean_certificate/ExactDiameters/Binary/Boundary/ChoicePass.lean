module

public import ExactDiameters.Binary.Boundary.ChoiceColumns
public import ExactDiameters.Binary.Tower.DuoReach

/-! # Using the three necessary costs of a two-sided lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

namespace Families

set_option maxHeartbeats 420000
set_option maxRecDepth 4096

private theorem from_table {α : Type} (xs : List α) (p : α → Bool) (q : α → α → Bool)
    {r : α × List α} {x : α}
    (hr : r ∈ (xs.filter p).map (fun v => (v,xs.filter (q v)))) (hx : x ∈ r.2) :
    x ∈ xs ∧ r.1 ∈ xs := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
  exact ⟨(List.mem_filter.mp hx).1,(List.mem_filter.mp hy).1⟩

private theorem triple10 {a b c g : Key}
    (h : decode g = decode a * decode b * decode c) :
    g.v &&& 511 = turn10 a (turn10 b c.v) := by
  obtain ⟨d,hd⟩ := DoubleSweep.key_exists (decode b * decode c)
  rw [mul_assoc, ← hd] at h
  rw [product_last10 h, ← product_last10 hd, low10]

private theorem mirror_triple10 {a b c g : Key}
    (h : decode g = decode a * decode b * decode c) :
    (mirror g).v &&& 511 = turn10 (mirror c) (turn10 (mirror b) (mirror a).v) := by
  apply triple10
  apply matrix_injective
  rw [decode_mirror,h]
  change reflect (matrix (decode a) * matrix (decode b) * matrix (decode c)) =
    matrix (decode (mirror c)) * matrix (decode (mirror b)) * matrix (decode (mirror a))
  rw [reflect_mul, reflect_mul, decode_mirror,decode_mirror,decode_mirror,mul_assoc]

private theorem bank_price10 (g : Key) : (at10 g).cost = bank10.price (g.v &&& 511) := by
  rw [at10_eq]
  have h : bank10.price = cost10 := by simp only [bank10]
  exact (entry_cost10 (g.v &&& 511) (col10_lt g) rfl).symm.trans (congrFun h _).symm

private theorem bounds10 {x y : Guide} {t : ℕ} (b : W)
    (hx : x ∈ table10.toList) (hy : y ∈ table10.toList)
    (h : floor10 t (apply10 x (origin10 y b)) = true)
    (he : bank10.head y = 0) :
    t ≤ bank10.price (bank10.adjust x (turn10 (mirror (embed (inverse9 b))) 0)) ∧
    t ≤ bank10.price (bank10.shift y (turn10 (embed (inverse9 b)) (bank10.tail x))) ∧
    t ≤ bank10.price (bank10.adjust y (turn10 (mirror (embed b)) (bank10.head x))) := by
  obtain ⟨i,hi,rfl⟩ := shifts10 _ hx
  obtain ⟨j,hj,rfl⟩ := shifts10 _ hy
  let g := sandwich10 i j b
  let X := lift (guide 9 i) 0
  let Y := lift (guide 9 j) 0
  have hg : decode g = decode X * decode (embed b) * decode (inverse Y) := by
    unfold X Y g
    rw [sandwich10_eq hi hj,decode_inverse,factor10_eq hi,factor10_eq hj]
  have hg' : decode (inverse g) = decode Y * decode (embed (inverse9 b)) * decode (inverse X) := by
    rw [decode_inverse,hg,inv_embed10,decode_inverse,decode_inverse,
      mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have hm := mirror_triple10 hg'
  change (mirror Y).v = 0 at he
  rw [he] at hm
  change floor10 t g = true at h
  simp only [floor10,min10,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [bank_price10] at h
  have hh : t ≤ bank10.price ((mirror (inverse g)).v &&& 511) ∧
      t ≤ bank10.price ((inverse g).v &&& 511) ∧ t ≤ bank10.price ((mirror g).v &&& 511) :=
    ⟨h.2.2.2,h.2.2.1,h.2.1⟩
  rw [hm,triple10 hg',mirror_triple10 hg] at hh
  exact hh

theorem all10 {t : ℕ} {f : Key → Bool} {b : W}
    (h : match10 (build bank10 t (splits10 t)) f b = true)
    (floor : ∀ g, f g ≠ true → floor10 t g = true) :
    combine10 (splits10 t) f b = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro x hx
  by_contra hn
  obtain ⟨hx',hy'⟩ := from_table table10.toList (fun p => decide (p.cost ≤ t/2))
    (fun p v => v.cost + p.cost == t) hr hx
  exact hn (reached (m := bank10) (ls := splits10 t) (t := t)
    (back := turn10 (mirror (embed (inverse9 b))) 0) (pull := turn10 (embed (inverse9 b)))
    (push := turn10 (mirror (embed b))) (f := fun x y => f (apply10 x (origin10 y b)))
    h hr hx (fits10 _ _) (fits10 _ _) (fits10 _ _)
    (bounds10 b hx' hy' (floor _ hn)))

theorem send10 {a : ByteArray} {t : ℕ} {s : Tests} {b : W}
    {k d : ℕ} {f : Key → Bool}
    (h : act10 a f s k d t b = true) :
    combine10 (splits10 t) (assess10 a f s k t d) b = true := by
  refine all10 h ?_
  intro g hn
  by_contra hf
  exact hn (by simp [assess10,Bool.eq_false_iff.mpr hf])

private theorem triple11 {a b c g : Wide}
    (h : value11 g = value11 a * value11 b * value11 c) :
    g.w &&& 1023 = turn11 a (turn11 b c.w) := by
  obtain ⟨d,hd⟩ := key_exists (value11 b * value11 c)
  rw [mul_assoc, ← hd] at h
  rw [product_last11 h, ← product_last11 hd, low11]

private theorem mirror_triple11 {a b c g : Wide}
    (h : value11 g = value11 a * value11 b * value11 c) :
    (mirror11 g).w &&& 1023 = turn11 (mirror11 c) (turn11 (mirror11 b) (mirror11 a).w) := by
  apply triple11
  apply matrix_injective
  rw [value11_mirror,h]
  change reflect (matrix (value11 a) * matrix (value11 b) * matrix (value11 c)) =
    matrix (value11 (mirror11 c)) * matrix (value11 (mirror11 b)) * matrix (value11 (mirror11 a))
  rw [reflect_mul, reflect_mul, value11_mirror,value11_mirror,value11_mirror,mul_assoc]

private theorem bank_price11 (g : Wide) : (at11 g).cost = bank11.price (g.w &&& 1023) := by
  rw [plan_eq]
  have h : bank11.price = cost11 := by simp only [bank11]
  exact (entry_cost11 (g.w &&& 1023) (last_lt_size g) rfl).symm.trans (congrFun h _).symm

private theorem bounds11 {x y : Plan} {t : ℕ} (b : Key)
    (hx : x ∈ table11.toList) (hy : y ∈ table11.toList)
    (h : floor11 t (apply11 x (origin11 y b)) = true)
    (he : bank11.head y = 0) :
    t ≤ bank11.price (bank11.adjust x (turn11 (mirror11 (above (inverse b) 0)) 0)) ∧
    t ≤ bank11.price (bank11.shift y (turn11 (above (inverse b) 0) (bank11.tail x))) ∧
    t ≤ bank11.price (bank11.adjust y (turn11 (mirror11 (above b 0)) (bank11.head x))) := by
  obtain ⟨i,hi,rfl⟩ := shifts11 _ hx
  obtain ⟨j,hj,rfl⟩ := shifts11 _ hy
  let g := sandwich11 i j b
  let X := lift11 (Tower.build i) ⟨0,0⟩
  let Y := lift11 (Tower.build j) ⟨0,0⟩
  have hg : value11 g = value11 X * value11 (above b 0) * value11 (inverse11 Y) := by
    unfold X Y g
    rw [sandwich11_eq hi hj,value11_inverse,factor11_eq hi,factor11_eq hj]
  have hg' : value11 (inverse11 g) = value11 Y * value11 (above (inverse b) 0) * value11 (inverse11 X) := by
    rw [value11_inverse,hg,inv_embed11,value11_inverse,value11_inverse,
      mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
  have hm := mirror_triple11 hg'
  change (mirror11 Y).w = 0 at he
  rw [he] at hm
  change floor11 t g = true at h
  simp only [floor11,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [bank_price11] at h
  have hh : t ≤ bank11.price ((mirror11 (inverse11 g)).w &&& 1023) ∧
      t ≤ bank11.price ((inverse11 g).w &&& 1023) ∧ t ≤ bank11.price ((mirror11 g).w &&& 1023) :=
    ⟨h.2.2,h.2.1,h.1.2⟩
  rw [hm,triple11 hg',mirror_triple11 hg] at hh
  exact hh

theorem all11 {t : ℕ} {f : Wide → Bool} {b : Key}
    (h : match11 (build bank11 t (splits11 t)) f b = true)
    (floor : ∀ g, f g ≠ true → floor11 t g = true) :
    combine11 (splits11 t) f b = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro x hx
  by_contra hn
  obtain ⟨hx',hy'⟩ := from_table table11.toList (fun p => decide (p.cost ≤ t/2))
    (fun p v => v.cost + p.cost == t) hr hx
  exact hn (reached (m := bank11) (ls := splits11 t) (t := t)
    (back := turn11 (mirror11 (above (inverse b) 0)) 0) (pull := turn11 (above (inverse b) 0))
    (push := turn11 (mirror11 (above b 0))) (f := fun x y => f (apply11 x (origin11 y b)))
    h hr hx (fits11 _ _) (fits11 _ _) (fits11 _ _)
    (bounds11 b hx' hy' (floor _ hn)))

theorem send11 {a : ByteArray} {t : ℕ} {s : Tests} {b : Key}
    {keys : List ℕ}
    (h : act11 a keys s t b = true) :
    combine11 (splits11 t) (assess11 a keys s t) b = true := by
  refine all11 h ?_
  intro g hn
  by_contra hf
  exact hn (by simp [assess11,Bool.eq_false_iff.mpr hf])

end Families

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

variable {a : ByteArray} {k t p q l j r s d layers base depth m u : ℕ}
    {keys ts : List ℕ} {f : Key → Bool} {xs : List Request}

theorem choice_bounds (ha : labels a = true) (h : run9 a base depth xs = true)
    (hb : ∀ i, k-43 ≤ i → i < u → 0 < k-i ∧ base ≤ k-i ∧ i ∈ ts)
    (hm : ∀ x ∈ prepare10 a f (suite p q l j r s) k m d ts, x ∈ xs) :
    Guard10 k f u := by
  induction u with
  | zero => exact fun _ _ _ _ _ _ => Nat.zero_le _
  | succ u ih =>
    by_cases hr : u < k-43
    · exact fun i hi j hj x h => Nat.le_trans hr (initial10 i hi j hj x h)
    obtain ⟨hl,hu,hin⟩ := hb u (by omega) (by omega)
    have hmem : require9 a (k-u) m (act10 a f (suite p q l j r s) k d u) ∈ xs :=
      hm _ (List.mem_map.mpr ⟨u,hin,rfl⟩)
    have hg := ih (fun i hi hi' => hb i hi (by omega))
    exact hg.advance (by omega) (accept := assess10 a f (suite p q l j r s) k u d)
      (fun _ hx => exclude10 ha hg (by omega) hx) (by
        intro x hx
        obtain ⟨y,hy,hy'⟩ := tasks_complete ha h hl hu hmem x hx
        exact ⟨y,hy,Families.send10 hy'⟩)

theorem finish_choice (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (hg : Guard10 (65-t) (act11 a keys (suite p q l j r s) t) u)
    (test : upper10Check a (act11 a keys (suite p q l j r s) t) (suite p q l j r s)
      (65-t) u d layers = true) : Guard11 keys (t+1) :=
  h.advance (by omega) (accept := assess11 a keys (suite p q l j r s) t)
    (fun _ hx => exclude11 ha h hx) (by
      intro x hx
      obtain ⟨y,hy,hy'⟩ := no_open10 (upper10_sound ha (by omega) test hg) x hx
      exact ⟨y,hy,Families.send11 hy'⟩)

theorem ascend_sound (ha : labels a = true) (h : Guard11 keys t) (ht : t < 65)
    (range : ∀ i, 65-t-43 ≤ i → i < u → 0 < 65-t-i ∧ i ∈ ts)
    (check : ascend a keys (suite p q l j r s) t u m d layers ts = true) :
    Guard11 keys (t+1) := by
  simp only [ascend,install] at check
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp check
  refine finish_choice ha h ht ?_ hh
  refine choice_bounds (k := 65-t) (ts := ts) (m := m) (d := d) ha hl ?_ (fun _ hx => hx)
  intro i hi hu
  obtain ⟨hp,hm⟩ := range i hi hu
  exact ⟨hp,by omega,hm⟩

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
