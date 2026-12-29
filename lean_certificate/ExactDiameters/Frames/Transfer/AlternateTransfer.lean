module

public import ExactDiameters.Frames.Transfer.AlternateChange

/-! # Reaching every row of least inverse block -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

set_option autoImplicit false

variable {k q t target radius split cap limit bound j i : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {b y : E} {c : Chart} {a : ByteArray} {u : Arithmetic E}
    {ws : Paths k q E} {visit : Visit k E} {f : E → Bool} {ts : List ℕ}
    (M : Model o)

theorem reaches (ha : valid o c a cap = true) (hpv : permutes k q j = true)
    [BEq E] (hu : Agrees o u) (hw : Realized M ws) (hr : Respects o) (hh : Least o y)
    (ht : (get ps (o.col y)).word.length = t)
    (he : o.mul (get ps (o.col y)).build (o.inv b) = y) (hb : o.col b = 0)
    (hy : Minimal o ps y) (hn : o.normal (o.col y) = o.col y)
    (hl : target - t ≤ estimate o c a b) (hhigh : target ≤ M.len y)
    (h : sweep o u c a target visit ps ws (Vector.ofFn fun h => lower o h.val)
      limit split t = true) :
    visit (o.inv (o.join (o.block b) 0)) (get ps (o.col y)) (o.block b) (o.row b) = true := by
  let p := get ps (o.col y)
  let z := active c a (target-t) (o.block b) (width k q)
  have hz : z.testBit (o.row b) = true := active_hit (M.row_lt b) hl
  have hnz : z ≠ 0 := by intro h; simp [h] at hz
  have hm : o.col y ∈ candidates o ps t := by
    simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    exact ⟨M.col_lt y,hn,ht⟩
  let i := j * o.block b % blocks k q
  have hi : i < blocks k q := Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _))
  have hi' : permute k q i = o.block b := eq_of_beq (all_spec hpv _ (M.block_lt b))
  rw [sweep] at h
  have hf := Slices.spec h i (Nat.zero_le _) (by simpa using hi)
  rw [hi'] at hf
  dsimp only [inspect] at hf
  rw [M.present_of_high ha hb hl,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,beq_iff_eq] at hf
  have hx' := List.all_eq_true.mp (hf.resolve_left hnz) _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  dsimp only [test] at hx'
  have ht' : u.block (o.join (o.block b) 0) (o.inv p.build) = o.block (o.inv y) := by
    rw [hu.block,M.block_mul,← M.inv_product (p := p) he]
  change ((z &&& atV (gate o ps p)
      (u.col (o.join (o.block b) 0) (o.inv p.build) / (q+1))) == 0 ||
      (fixers o (o.col y) &&& atV (Vector.ofFn (n := blocks k q) (fun h => lower o h.val))
        (u.block (o.join (o.block b) 0) (o.inv p.build))) != 0 ||
      _) = true at hx'
  rw [ht',atV_ofFn _ (M.block_lt _),no_reduction M hr hh,
    bne_self_eq_false,Bool.or_false,Bool.or_eq_true,beq_iff_eq,hu.col] at hx'
  let js := z &&& atV (gate o ps p) (tail o p (o.block b))
  have hj : js.testBit (o.row b) = true := by
    unfold js
    rw [Nat.testBit_and,hz,Bool.true_and,
      gate_eq (M.tail_lt _ _)]
    exact asMask_hit (M.groups_mem hy hb he)
  have hs := hx'.resolve_left (show js ≠ 0 by intro h; simp [h] at hj)
  rw [hu.col] at hs
  have he' := scan_sound hs hj
  rw [Nat.zero_add,Bool.or_eq_true] at he'
  exact he'.resolve_left (fun h => hhigh.not_gt (changes_sound M hu ha hw hb he h))

end UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

end

/-! ## Completeness of the inverse-block test -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

set_option autoImplicit false

variable {k q t target radius split cap limit bound j i : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {b y : E} {c : Chart} {a : ByteArray} {u : Arithmetic E}
    {ws : Paths k q E} {visit : ℕ → Visit k E} {f : E → Bool} {ts : List ℕ}
    (M : Model o)

theorem eligible [BEq E] {bound : ℕ} (ht : target ≤ bound) (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hv : all (good o ps radius) (count k q) = true) (hu : permutes k q j = true)
    (hs : AllSigns M) (hx : Agrees o u) (hw : Realized M ws) (hr : Respects o)
    (hf : ∀ i y b, o.col b = 0 → Minimal o ps y → bound ≤ M.len y →
      o.mul (get ps (o.col y)).build (o.inv b) = y →
      visit i (o.inv (o.join (o.block b) 0)) (get ps (o.col y)) (o.block b) (o.row b) = true →
      restore o f y = true)
    (bands : ts.all (fun i => sweep o u c a target (visit i) ps ws
      (Vector.ofFn fun h => lower o h.val) limit split i) = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts)
    (g : E) (hg : bound ≤ M.len g) : f g = true := by
  apply seen_sound M hs
  by_contra hn
  obtain ⟨y,hy,hny,hcol,hmin,hskip⟩ := least_inverse M hv hg hn
  let p := get ps (o.col y)
  obtain ⟨hc,htop,_⟩ := good_spec (all_spec hv _ (M.col_lt y))
  obtain ⟨r,hr₀,her⟩ := M.enc.split_off_column p.build y hc
  let b := o.inv r
  have hb : o.col b = 0 := M.inv_zero hr₀
  have he : o.mul p.build (o.inv b) = y := by unfold b; rw [M.inv_twice]; exact her
  have hl : target - p.word.length ≤ estimate o c a b := by
    have hh := M.subgroup_bound ha b hb
    have hw : M.len p.build ≤ p.word.length := (M.plan_cost hp _).1
    have hd : M.len (o.mul p.build (o.inv b)) ≤ M.len p.build + M.len (o.inv b) :=
      M.enc.len_mul _ _
    rw [M.len_inv,he] at hd
    omega
  have hl' : target ≤ cap + p.word.length :=
    Nat.sub_le_iff_le_add.mp (hl.trans (M.estimate_le ha b hb))

  have he' := reaches M ha hu hx hw hr hskip rfl he hb hmin hcol hl (ht.trans hy)
    (List.all_eq_true.mp bands _ (range _ hl' htop))
  exact hny (seen_self M (hf p.word.length y b hb hmin hy he he'))

end UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

end

/-! ## Upper bound transfer with precomputed alternative lifts -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

set_option autoImplicit false

open Cluster

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {threshold base first layers undo : ℕ} {a : ByteArray} {c : Chart}
    {small : Plans k q E} {sel : Visit k E} {ts : List ℕ}
    {v : Arithmetic E} {passed : E → Bool} {ws : Paths k q E} {limit : ℕ}

theorem transfer_rows [BEq E] {inspect : E → Bool} {scanAt : ℕ → Visit k E}
    (hr : Fits M N r) (hc : AllSigns M)
    (hp : ps = plans z radius) (hv : all (good z ps radius) (count (k+1) q) = true)
    (ha : ∀ a, inspect a = true → ∀ i < signs k, Covered N r ps target keys t (o.flip i a))
    (hsmall : small = plans o first) (hgood : all (good o small first) (count k q) = true)
    (hm : permutes k q undo = true) (hd : valid o c a base = true)
    (hx : Agrees o v) (hw : Realized M ws) (hrv : Respects o)
    (hstep : ∀ i y b, o.col b = 0 → threshold ≤ M.len y →
      o.mul (get small (o.col y)).build (o.inv b) = y →
      scanAt i (o.inv (o.join (o.block b) 0)) (get small (o.col y)) (o.block b) (o.row b) = true →
      visit o small v passed (o.inv (o.join (o.block b) 0)) (get small (o.col y))
        (o.block b) (o.row b) = true)
    (bands : ts.all (fun i => sweep o v c a threshold (scanAt i) small ws
      (Vector.ofFn fun h => lower o h.val) limit layers i) = true)
    (range : ∀ t, threshold ≤ base+t → t ≤ first → t ∈ ts)
    (ht : threshold ≤ target-t)
    (hpass : ∀ b, target-t ≤ M.len b → passed b = true →
      Cluster.test o inspect b = true) :
    Handled z N ps target keys t := by
  classical
  let f := fun b => decide (Covered N r ps target keys t b)
  have hand (a : E) (h : inspect a = true) :
      ∀ i < signs k, f (o.flip i a) = true :=
    fun i hi => decide_eq_true (ha a h i hi)
  have vis := visit_sound M (ps := small) (target := target-t) (f := f) (passed := passed) hx
    (fun b hb h => restore_of_test M hc hand (hpass b hb h))
  have cov := eligible M (visit := scanAt) ht hd hsmall hgood hm hc hx hw hrv
    (fun i y b hb hmin hy he h => vis y b hb hmin hy he (hstep i y b hb (ht.trans hy) he h)) bands range
  intro y hy hn hmin ht'
  obtain ⟨_,b,he,hb⟩ := split M N hr hp hv y
  have high : target ≤ N.len y := hy.1
  have good : Covered N r ps target keys t b := of_decide_eq_true (cov b (by omega))
  exact good y hy hn hmin ht' he

theorem transfer [BEq E] [BEq F] [LawfulBEq F] (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N)
    (hl : Compatible o z r) (hu : Agrees z u) (hs : stable z ps = true)
    (hp : ps = plans z radius) (hv : all (good z ps radius) (count (k+1) q) = true)
    (ha : Recognizes N target keys accept)
    (hsmall : small = plans o first) (hgood : all (good o small first) (count k q) = true)
    (hm : permutes k q undo = true) (hd : valid o c a base = true)
    (hx : Agrees o v) (hw : Realized M ws) (hrv : Respects o)
    (bands : ts.all (sweep o v c a threshold (visit o small v passed) small ws
      (Vector.ofFn fun h => lower o h.val) limit layers) = true)
    (range : ∀ t, threshold ≤ base+t → t ≤ first → t ∈ ts)
    (ht : threshold ≤ target-t)
    (hpass : ∀ b, target-t ≤ M.len b → passed b = true →
      Cluster.test o (Cluster.testRow o z u r ps accept (Cluster.index o z u ps t)) b = true) :
    Handled z N ps target keys t := by
  exact transfer_rows M N (scanAt := fun _ => visit o small v passed) hr hc hp hv (fun _ h => test_row M N hr hc hc' hl hu hs ha h)
    hsmall hgood hm hd hx hw hrv (fun _ _ _ _ _ _ h => h) bands range ht hpass

variable {d : Data k q E F} {times : List ℕ}

theorem range_handled [BEq E] [BEq F] [LawfulBEq F] (h : Correct M N d base first radius undo)
    (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N) (hl : Compatible o z r)
    (hv : Agrees o v) (hu : Agrees z u) (hm : Ceiling M cap)
    (ho : (q+1)%2 ≠ 0) (hrv : Respects o)
    (ht : 0 < target) (hth : threshold ≤ target-t)
    (hband : Alternates.range o v z u r d cap target threshold limit layers keys times ts = true)
    (hall : ∀ i, threshold ≤ base+i → i ≤ first → i ∈ ts) (hin : t ∈ times) :
    Handled z N d.outer target keys t := by
  let accept := conclude o z v u r d cap target keys
  have hacc : Recognizes N target keys accept := conclude_sound M N h hr hv hu hm (fun h => (ho h).elim) ht
  refine transfer M N
    hr hc hc' hl hu h.stable h.large h.largeGood hacc h.small h.smallGood h.perm h.valid
    hv h.inner hrv hband hall hth ?_
  intro b hb hf
  let testAt := Cluster.test o (Cluster.testRow o z u r d.outer accept (Cluster.index o z u d.outer t))
  have hm' : (target-t,testAt) ∈ tests o z v u r d cap target keys times :=
    List.mem_map.mpr ⟨t,hin,rfl⟩
  have hh := List.all_eq_true.mp hf _ hm'
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at hh
  rcases hh with (⟨he,hne⟩|⟨hp,hq|hs⟩)|h
  · exact (ho he).elim
  · have := fast_cost M N h hv _ _ hq
    omega
  · have := strong_cost M N h hv _ _ hs
    omega
  exact h

end UnitriangularModularDiameter.Exact.Frames.Relay.Alternates

end
