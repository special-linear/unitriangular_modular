module

public import ExactDiameters.Binary.Tower.TowerLength
public import BinaryRungs
meta import BinaryShifts

/-! # Restoring all orientations and subtracting the costs of both ends -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

variable {i j k t : ℕ} {keys : List ℕ} {g h : Wide} {u b : Key} {x : W}

theorem residual_high {m n : ℕ} {a : Unitriangular (m+1) 2} {b : Unitriangular m 2}
    (ht : n ≤ k) (ha : High k a)
    (hs : wordLength a ≤ wordLength b + n ∧
      (wordLength a : ZMod 2) = ↑(wordLength b + n)) : High (k-n) b := by
  refine ⟨by have := ha.1; omega,fun _ => ?_⟩
  suffices he : (wordLength b : ZMod 2) + n = ((k-n : ℕ) : ZMod 2) + n from
    add_right_cancel he
  rw [← Nat.cast_add,← Nat.cast_add,← hs.2,ha.2 (dvd_refl 2),Nat.sub_add_cancel ht]

theorem mid11 (hi : i < 1024) (hj : j < 1024) (h : (build i).cost + (build j).cost = t)
    (ht : t ≤ 65) (hb : High 65 (value11 (sandwich11 i j b))) : High (65-t) (decode b) := by
  subst t
  exact residual_high ht hb (budget11 hi hj b)

theorem mid10 (hi : i < 512) (hj : j < 512) (h : (guide 9 i).cost + (guide 9 j).cost = t)
    (ht : t ≤ k) (hx : High k (decode (sandwich10 i j x))) : High (k-t) (small x) := by
  subst t
  exact residual_high ht hx (budget10 hi hj x)

/-- A missing representative of the odd sphere of radius 65. -/
def Missing (keys : List ℕ) (g : Wide) :=
  High 65 (value11 g) ∧ ¬Listed keys g

theorem missing_congr (he : value11 g = value11 h) (hg : Missing keys g) : Missing keys h := by
  unfold Missing Listed at *
  rwa [← he]

theorem missing_inv (hg : Missing keys g) : Missing keys (inverse11 g) :=
  ⟨by simpa only [High,value11_inverse,length_inv] using hg.1,fun h => hg.2 (listed_inverse h)⟩

theorem missing_mirror (hg : Missing keys g) : Missing keys (mirror11 g) := by
  refine ⟨?_,fun h => hg.2 (listed_mirror h)⟩
  simpa only [High,length_reflect (value11_mirror g)] using hg.1

/-- A residual is retained if a later test can fail on any orientation. -/
def Open10 (k : ℕ) (f : Key → Bool) (x : Key) :=
  High k (decode x) ∧ ∃ y, Orientation (decode x) (decode y) ∧ ∀ z, decode z = decode y → f z ≠ true

def Open9 (k : ℕ) (f : W → Bool) (x : W) :=
  High k (small x) ∧ ∃ y, Orientation (small x) (small y) ∧ ∀ z, small z = small y → f z ≠ true

theorem reorient_inv {d : ℕ} {v w : Unitriangular d 2} (h : Orientation v w) :
    Orientation v⁻¹ w := by
  unfold Orientation
  rw [inv_inv]
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem reorient_flip {d : ℕ} {v w x : Unitriangular d 2} (he : matrix x = reflect (matrix v))
    (h : Orientation v w) : Orientation x w := by
  have hh := reflected_inverse he
  unfold Orientation
  rw [hh,he,reflect_reflect,reflect_reflect]
  rcases h with h|h|h|h
  · exact Or.inr (Or.inr (Or.inl (congrArg matrix h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg matrix h)))
  · exact Or.inl (matrix_injective (h.trans he.symm))
  · exact Or.inr (Or.inl (matrix_injective (h.trans hh.symm)))

theorem open10_congr {f : Key → Bool} (he : decode u = decode b) (h : Open10 k f u) :
    Open10 k f b := by unfold Open10 at *; rwa [← he]

theorem open10_inv {f : Key → Bool} (h : Open10 k f b) : Open10 k f (inverse b) := by
  obtain ⟨hh,y,ho,hy⟩ := h
  rw [Open10,decode_inverse]
  exact ⟨by simpa only [High,length_inv] using hh,y,reorient_inv ho,hy⟩

theorem open10_mirror {f : Key → Bool} (h : Open10 k f b) : Open10 k f (mirror b) := by
  obtain ⟨hh,y,ho,hy⟩ := h
  exact ⟨by simpa only [High,length_reflect (decode_mirror b)] using hh,
    y,reorient_flip (decode_mirror b) ho,hy⟩

theorem open9_congr {f : W → Bool} {y : W} (he : small x = small y) (h : Open9 k f x) :
    Open9 k f y := by unfold Open9 at *; rwa [← he]

theorem open9_inv {f : W → Bool} (h : Open9 k f x) : Open9 k f (inverse9 x) := by
  obtain ⟨hh,y,ho,hy⟩ := h
  rw [Open9,small_inverse]
  exact ⟨by simpa only [High,length_inv] using hh,y,reorient_inv ho,hy⟩

theorem open9_flip {f : W → Bool} (h : Open9 k f x) : Open9 k f (flip x) := by
  obtain ⟨hh,y,ho,hy⟩ := h
  exact ⟨by simpa only [High,length_reflect (small_flip x)] using hh,
    y,reorient_flip (small_flip x) ho,hy⟩

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Exhaustion by the least total cost of two column words -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

variable {i j k t : ℕ} {keys : List ℕ} {g : Wide} {b : Key} {f : Key → Bool}

/-- Every missing matrix needs at least this much length outside its middle block. -/
def Guard11 (keys : List ℕ) (t : ℕ) :=
  ∀ i < 1024, ∀ j < 1024, ∀ b, Missing keys (sandwich11 i j b) →
    t ≤ (build i).cost + (build j).cost

def Guard10 (k : ℕ) (f : Key → Bool) (t : ℕ) :=
  ∀ i < 512, ∀ j < 512, ∀ b, Open10 k f (sandwich10 i j b) →
    t ≤ (guide 9 i).cost + (guide 9 j).cost

theorem initial11 : Guard11 keys 12 := by
  intro i hi j hj b h
  have hh : 65 ≤ length11 (sandwich11 i j b) := h.1.1
  have := upper10 b
  have := (budget11 hi hj b).1
  omega

theorem initial10 : Guard10 k f (k-43) := by
  intro i hi j hj x h
  have hh : k ≤ len (sandwich10 i j x) := h.1.1
  have := limit9 x
  have := (budget10 hi hj x).1
  omega

private theorem outside11_of_each (g : Wide) (t limit : ℕ) (ps : List Plan)
    (test : ∀ p ∈ ps, t ≤ p.cost + cost11 (turn11 g p.col)) :
    outside11 g t (ps.filter fun p => decide (p.cost ≤ limit)) = true := by
  rw [outside11,List.all_eq_true]
  intro p hp
  exact decide_eq_true (test p (List.mem_filter.mp hp).1)

private theorem outside10_of_each (g : Key) (t limit : ℕ) (ps : List Guide)
    (test : ∀ p ∈ ps, t ≤ p.cost + cost10 (turn10 g p.col)) :
    outside10 g t (ps.filter fun p => decide (p.cost ≤ limit)) = true := by
  rw [outside10,List.all_eq_true]
  intro p hp
  exact decide_eq_true (test p (List.mem_filter.mp hp).1)

attribute [local irreducible] table11 table10

private theorem prices11 :
    ∀ j : Fin 1024, cost11 j.val.toUInt64 = (build j.val).cost := by native_decide

theorem entry_cost11 (v : W) {i : ℕ} (hi : i < 1024) (he : i = v.toNat) :
    cost11 v = (build i).cost := by
  subst i
  have hh : cost11 v.toNat.toUInt64 = (build v.toNat).cost := prices11 ⟨_,hi⟩
  have hv : v.toNat.toUInt64 = v := UInt64.ofNat_toNat
  rwa [hv] at hh

theorem Guard11.shift (h : Guard11 keys t) (hg : Missing keys g) (j : ℕ) (hj : j < 1024) :
    t ≤ (build j).cost + cost11 (turn11 g j.toUInt64) := by
  obtain ⟨x,i,hi,he,eq⟩ := right11 g hj
  have hl := h i hi j hj x (missing_congr eq.symm hg)
  have hv := entry_cost11 (turn11 g j.toUInt64) hi he
  exact hl.trans_eq ((Nat.add_comm _ _).trans (congrArg ((build j).cost + ·) hv.symm))

private theorem all_shifts11 (g : Wide) (t limit : ℕ) (ps : List Plan)
    (listed : ∀ p ∈ ps, ∃ j < 1024, p = build j)
    (test : ∀ j < 1024, t ≤ (build j).cost + cost11 (turn11 g j.toUInt64)) :
    outside11 g t (ps.filter fun p => decide (p.cost ≤ limit)) = true := by
  refine outside11_of_each g t limit ps ?_
  intro p hp
  obtain ⟨j,hj,rfl⟩ := listed p hp
  exact test j hj

theorem Guard11.outside (h : Guard11 keys t) (hg : Missing keys g) (limit : ℕ) :
    outside11 g t (first11 limit) = true :=
  all_shifts11 g t limit table11.toList shifts11 (h.shift hg)

private theorem prices10 :
    ∀ j : Fin 512, cost10 j.val.toUInt64 = (guide 9 j.val).cost := by native_decide

theorem entry_cost10 (v : W) {i : ℕ} (hi : i < 512) (he : i = v.toNat) :
    cost10 v = (guide 9 i).cost := by
  subst i
  have hh : cost10 v.toNat.toUInt64 = (guide 9 v.toNat).cost := prices10 ⟨_,hi⟩
  have hv : v.toNat.toUInt64 = v := UInt64.ofNat_toNat
  rwa [hv] at hh

theorem Guard10.shift (h : Guard10 k f t) (hb : Open10 k f b) (j : ℕ) (hj : j < 512) :
    t ≤ (guide 9 j).cost + cost10 (turn10 b j.toUInt64) := by
  obtain ⟨x,i,hi,he,eq⟩ := right10 b hj
  have hl := h i hi j hj x (open10_congr eq.symm hb)
  have hv := entry_cost10 (turn10 b j.toUInt64) hi he
  exact hl.trans_eq ((Nat.add_comm _ _).trans (congrArg ((guide 9 j).cost + ·) hv.symm))

private theorem all_shifts10 (b : Key) (t limit : ℕ) (ps : List Guide)
    (listed : ∀ p ∈ ps, ∃ j < 512, p = guide 9 j)
    (test : ∀ j < 512, t ≤ (guide 9 j).cost + cost10 (turn10 b j.toUInt64)) :
    outside10 b t (ps.filter fun p => decide (p.cost ≤ limit)) = true := by
  refine outside10_of_each b t limit ps ?_
  intro p hp
  obtain ⟨j,hj,rfl⟩ := listed p hp
  exact test j hj

theorem Guard10.outside (h : Guard10 k f t) (hb : Open10 k f b) (limit : ℕ) :
    outside10 b t (first10 limit) = true :=
  all_shifts10 b t limit table10.toList shifts10 (h.shift hb)

/-- After testing all residuals of the required length, the outside
budget increases by one. Inversion interchanges the two chosen words. -/
theorem Guard11.advance (h : Guard11 keys t) (ht : t ≤ 65)
    {accept : Wide → Bool} (ha : ∀ g, Missing keys g → accept g ≠ true)
    (test : ∀ b, High (65-t) (decode b) →
      ∃ c, decode c = decode b ∧ combine11 (splits11 t) accept c = true) :
    Guard11 keys (t+1) := by
  have no (i : ℕ) (hi : i < 1024) (j : ℕ) (hj : j < 1024) (b : Key)
      (hg : Missing keys (sandwich11 i j b))
      (hs : (build i).cost + (build j).cost = t)
      (hle : (build j).cost ≤ (build i).cost) : False := by
    obtain ⟨c,he,hc⟩ := test b (mid11 hi hj hs ht hg.1)
    have hv : value11 (sandwich11 i j c) = value11 (sandwich11 i j b) := by
      rw [sandwich11_eq hi hj,sandwich11_eq hi hj,above_congr he]
    exact ha _ (missing_congr hv.symm hg) (both11 hi hj hs hle hc)
  intro i hi j hj b hg
  have hh := h i hi j hj b hg
  by_contra hn
  rcases le_total (build j).cost (build i).cost with hc|hc
  · exact no i hi j hj b hg (by omega) hc
  have he := (sandwich11_inv hi hj b).trans (value11_inverse _).symm
  exact no j hj i hi (inverse b) (missing_congr he.symm (missing_inv hg)) (by omega) hc

theorem Guard10.advance (h : Guard10 k f t) (ht : t ≤ k)
    {accept : Key → Bool} (ha : ∀ b, Open10 k f b → accept b ≠ true)
    (test : ∀ x, High (k-t) (small x) →
      ∃ y, small y = small x ∧ combine10 (splits10 t) accept y = true) :
    Guard10 k f (t+1) := by
  have no (i : ℕ) (hi : i < 512) (j : ℕ) (hj : j < 512) (x : W)
      (hg : Open10 k f (sandwich10 i j x))
      (hs : (guide 9 i).cost + (guide 9 j).cost = t)
      (hle : (guide 9 j).cost ≤ (guide 9 i).cost) : False := by
    obtain ⟨y,he,hy⟩ := test x (mid10 hi hj hs ht hg.1)
    have hv : decode (sandwich10 i j y) = decode (sandwich10 i j x) := by
      rw [sandwich10_eq hi hj,sandwich10_eq hi hj,embed_congr _ _ he]
    exact ha _ (open10_congr hv.symm hg) (both10 hi hj hs hle hy)
  intro i hi j hj x hg
  have hh := h i hi j hj x hg
  by_contra hn
  rcases le_total (guide 9 j).cost (guide 9 i).cost with hc|hc
  · exact no i hi j hj x hg (by omega) hc
  have he := (sandwich10_inv hi hj x).trans (decode_inverse _).symm
  exact no j hj i hi (inverse9 x) (open10_congr he.symm (open10_inv hg)) (by omega) hc

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Transporting a missing matrix through the packed tests -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open FixedModulus.Binary

variable {k t depth limit : ℕ} {a : ByteArray} {keys : List ℕ}
    {x : W} {g : Wide} {b : Key} {f : Key → Bool}

theorem reveal10_sound (h : Open10 k f b) (test : reveal10 f b = true) : False := by
  obtain ⟨_,u,ho,hu⟩ := h
  simp only [reveal10,Bool.and_eq_true] at test
  rcases ho with he|he|he|he
  · exact hu b he.symm test.1.1
  · exact hu (inverse b) ((decode_inverse b).trans he.symm) test.2.1
  · exact hu (mirror b) (matrix_injective ((decode_mirror b).trans he.symm)) test.1.2
  exact hu (mirror (inverse b)) (matrix_injective (by rw [decode_mirror,decode_inverse,he]))
    test.2.2

theorem reveal9_sound {f : W → Bool} (h : Open9 k f x) (test : reveal9 f x = true) : False := by
  obtain ⟨_,u,ho,hu⟩ := h
  simp only [reveal9,Bool.and_eq_true] at test
  rcases ho with he|he|he|he
  · exact hu x he.symm test.1.1
  · exact hu (inverse9 x) ((small_inverse x).trans he.symm) test.2.1
  · exact hu (flip x) (matrix_injective ((small_flip x).trans he.symm)) test.1.2
  exact hu (flip (inverse9 x)) (matrix_injective (by rw [small_flip,small_inverse,he]))
    test.2.2

theorem no_open10 (closed : ∀ b, ¬Open10 k f b) (b : Key) (hb : High k (decode b)) :
    ∃ c, decode c = decode b ∧ f c = true := by
  by_contra hn
  exact closed b ⟨hb,b,Or.inl rfl,fun c h e => hn ⟨c,h,e⟩⟩

theorem no_open9 {f : W → Bool} (closed : ∀ x, ¬Open9 k f x) (x : W) (hx : High k (small x)) :
    ∃ y, small y = small x ∧ f y = true := by
  by_contra hn
  exact closed x ⟨hx,x,Or.inl rfl,fun y h e => hn ⟨y,h,e⟩⟩

theorem shift11_required (guard : Guard11 keys t) (h : Missing keys g) :
    shift11 (first11 limit) t g = true := by
  simp only [shift11,Bool.and_eq_true]
  exact ⟨⟨guard.outside h _,guard.outside (missing_mirror h) _⟩,
    guard.outside (missing_inv h) _,guard.outside (missing_mirror (missing_inv h)) _⟩

theorem shift10_required (guard : Guard10 k f t) (h : Open10 k f b) :
    shift10 (first10 limit) t b = true := by
  simp only [shift10,Bool.and_eq_true]
  exact ⟨⟨guard.outside h _,guard.outside (open10_mirror h) _⟩,
    guard.outside (open10_inv h) _,guard.outside (open10_mirror (open10_inv h)) _⟩

theorem reject11 (ha : labels a = true) (guard : Guard11 keys t)
    (h : Missing keys g) : promote11 a keys (first11 limit) t g ≠ true := by
  rw [promote11,shift11_required guard h,Bool.not_true,Bool.false_or]
  exact fun hf => h.2 (finish11_sound ha hf h.1.1)

theorem reject10 (ha : labels a = true) (guard : Guard10 k f t) (hk : 0 < k)
    (h : Open10 k f b) : promote10 a f (first10 limit) k t depth b ≠ true := by
  rw [promote10,shift10_required guard h,Bool.not_true,Bool.false_or]
  intro hs
  rcases Bool.or_eq_true_iff.mp hs with hs|hs
  · have := solves_sound ha hs
    have hh : k ≤ len b := h.1.1
    omega
  exact reveal10_sound h hs

theorem reject9 {f : W → Bool} (ha : labels a = true) (hk : 0 < k)
    (h : Open9 k f x) : group9 a k depth f x ≠ true := by
  intro hs
  rcases Bool.or_eq_true_iff.mp hs with hs|hs
  · have := solves9_sound ha hs
    have hh : k ≤ size9 x := h.1.1
    omega
  exact reveal9_sound h hs

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Reaching every requested size-nine residual in one sweep -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

open BinaryBall (size distance)

set_option maxHeartbeats 280000

variable {a : ByteArray} {k d base depth layers i : ℕ} {f : W → Bool}
    {xs : List Request} {x : W}

private theorem batchRead {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (hi : i < n) :
    (Vector.ofFn f).toArray[i]! = f ⟨i,hi⟩ := by
  simp [getElem!_pos, hi]

private theorem member {n : ℕ} (f : ℕ → Guide) (hi : i < n) :
    f i ∈ (Vector.ofFn (n := n) fun j => f j.val).toList := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i,by simpa using hi,?_⟩
  simp

private theorem recover9 (x : W) :
    small ((guide 8 (col9 x)).up.act
      (spread ((gather (run x (plan9 x).down)).toNat.toUInt64))) = small x := by
  have he := restored _ (clear9 checked_plans x)
  rw [guide9_up (col9_lt x), Nat.toUInt64, UInt64.ofNat_toNat]
  have hw : (prepare 8 (col9 x)).up = (plan9 x).down.reverse := by rw [plan9_eq]; rfl
  rw [hw, run_congr _ _ _ he, run_back]

theorem odd9 (h : High k (small x)) :
    decide (k % 2 = 1) = shade (embed x) := by
  have he := (shade_size9 x).trans (h.2 (dvd_refl 2))
  have key : ∀ (u : ZMod 2) (b : Bool), val b = u → decide (u.val = 1) = b := by decide
  simpa only [ZMod.val_natCast] using key _ _ he

private theorem used_row {α : Type} {rs : List α} {x : α} (h : x ∈ rs) :
    rs.isEmpty = false := by
  cases rs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons _ _ => rfl

private theorem reaches_nine {p : Guide} (h : run9 a base depth xs = true)
    (hi : i < size) (hd : distance a i ≤ 34)
    (hp : p.cost ≤ 15) (hp' : p ∈ table9.toList)
    (hprice : k ≤ distance a i + p.cost) (hb : base ≤ k)
    (hm : require9 a k layers f ∈ xs)
    (hmin' : min9 (p.up.act (spread i.toUInt64)) p.cost = true)
    (hodd : decide (k % 2 = 1) = shade (embed (p.up.act (spread i.toUInt64)))) :
    group9 a k layers f (p.up.act (spread i.toUInt64)) = true := by
  let d := distance a i
  let r := p.up.act (spread i.toUInt64)
  have hm₁ : p ∈ (offers9 base).toArray[d]! := by
    rw [offers9,batchRead _ (by omega : d < 35),List.mem_filter]
    exact ⟨hp',decide_eq_true (hb.trans hprice)⟩
  let rs := (work9 xs).toArray[d+p.cost]!
  have hm₂ : require9 a k layers f ∈ rs := by
    unfold rs
    rw [work9,batchRead _ (by omega : d+p.cost < 50),row9,List.mem_filter]
    exact ⟨hm,decide_eq_true hprice⟩
  have he : rs.isEmpty = false := used_row hm₂
  have h' := Slices.spec h i (Nat.zero_le _) (by simpa using hi)
  have hf := List.all_eq_true.mp h' _ hm₁
  change (rs.isEmpty || (!min9 r p.cost ||
    rs.all fun s => decide (s.1 % 2 = 1) != shade (embed r) || s.2 r)) = true at hf
  rw [he,hmin',Bool.not_true,Bool.false_or,Bool.false_or] at hf
  have hl := List.all_eq_true.mp hf _ hm₂
  change decide (k % 2 = 1) = shade (embed r) at hodd
  change (decide (k % 2 = 1) != shade (embed r) || group9 a k layers f r) = true at hl
  rw [hodd,bne_self_eq_false,Bool.false_or] at hl
  exact hl

theorem batch_hit (ha : labels a = true) (h : run9 a base depth xs = true)
    (hk : 0 < k) (hb : base ≤ k) (hm : require9 a k layers f ∈ xs)
    (hx : Open9 k f x) (hmin : ∀ y, Open9 k f y → (at9 x).cost ≤ (at9 y).cost) :
    False := by
  let i := (gather (run x (plan9 x).down)).toNat
  let d := distance a i
  let p := guide 8 (col9 x)
  let r := p.up.act (spread i.toUInt64)
  have hr : Open9 k f r := open9_congr (recover9 x).symm hx
  rw [at9_eq] at hmin
  have hmin' : min9 r p.cost = true := by
    simp only [min9,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hmin _ (open9_flip hr),hmin _ (open9_inv hr),
      hmin _ (open9_flip (open9_inv hr))⟩
  have hi : i < size := gather_lt _
  have hd : d ≤ 34 := label_cap ha hi
  have hp : p.cost ≤ 15 := costs9 ⟨_,col9_lt x⟩
  have hprice : k ≤ d + p.cost := by
    have := (short_run x (plan9 x).down).trans
      (Nat.add_le_add_right (clear_bound ha (clear9 checked_plans x)) _)
    change size9 x ≤ d + (plan9 x).down.length at this
    rw [plan9_eq] at this
    exact hx.1.1.trans this
  exact reject9 ha hk hr (reaches_nine (p := p) (i := i) h hi hd hp
    (member (guide 8) (col9_lt x)) hprice hb hm hmin' (odd9 hr.1))

theorem tasks_complete (ha : labels a = true) (h : run9 a base depth xs = true)
    (hk : 0 < k) (hb : base ≤ k) (hm : require9 a k layers f ∈ xs) :
    ∀ x, High k (small x) → ∃ y, small y = small x ∧ f y = true := by
  classical
  apply no_open9
  intro b hbad
  have ex : ∃ n, ∃ x, Open9 k f x ∧ (at9 x).cost = n := ⟨_,b,hbad,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ex
  exact batch_hit ha h hk hb hm hx (fun y hy =>
    he.le.trans (Nat.find_min' ex ⟨y,hy,rfl⟩))

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## From a lower range of outer costs to a new column threshold -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

variable {k t r s base depth limit m d : ℕ} {a : ByteArray} {keys ts : List ℕ}
    {f : Key → Bool} {xs : List Request}

theorem lower_costs (ha : labels a = true) (h : run9 a base depth xs = true)
    (hb : ∀ i, k-43 ≤ i → i < r → 0 < k-i ∧ base ≤ k-i ∧ i ∈ ts)
    (hm : ∀ x ∈ bridge a f k limit m d ts, x ∈ xs) :
    Guard10 k f r := by
  induction r with
  | zero => exact fun _ _ _ _ _ _ => Nat.zero_le _
  | succ r ih =>
    by_cases hr : r < k-43
    · exact fun i hi j hj x h => Nat.le_trans hr (initial10 i hi j hj x h)
    obtain ⟨hl,hu,hin⟩ := hb r (by omega) (by omega)
    have hmem : require9 a (k-r) m (next10 a f k limit d r) ∈ xs :=
      hm _ (List.mem_map.mpr ⟨r,hin,rfl⟩)
    have hg := ih (fun i hi hi' => hb i hi (by omega))
    exact hg.advance (by omega) (fun _ hx => reject10 ha hg (by omega) hx)
      (tasks_complete ha h hl hu hmem)

theorem raise_outer (ha : labels a = true) (h : Guard11 keys t) (ht : t ≤ 65)
    (hg : Guard10 (65-t) (next11 a keys limit t) s)
    (rest : ∀ b, Guard10 (65-t) (next11 a keys limit t) s →
      ¬Open10 (65-t) (next11 a keys limit t) b) : Guard11 keys (t+1) :=
  h.advance ht (fun _ hx => reject11 ha h hx) (no_open10 (fun b => rest b hg))

theorem top_cover (h : ∀ g, ¬Missing keys g) : Covers 10 2 65 keys := by
  intro g hg
  obtain ⟨b,rfl⟩ := key_exists g
  by_contra hn
  exact h b ⟨hg,hn⟩

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end
