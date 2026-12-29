module

public import ExactDiameters.Frames.Reduction.FrameGroups

/-! # Coverage of a high-distance set from the column bands -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q cap radius target split u : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {xs : Options k q E} {c : Chart} {a : ByteArray}
    {keys ts : List ℕ} {b y : E}

theorem possible_of_slot {bound off j n : ℕ} (hj : j < n) (hu : bound ≤ dist a (off+j)) :
    possible a bound off n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [possible,Bool.or_eq_true,decide_eq_true_eq]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
    · exact Or.inl hu
    · exact Or.inr (ih hl)

namespace Model

variable (M : Model o)

include M in
theorem present_of_high (ha : valid o c a cap = true) (hb : o.col b = 0)
    {bound : ℕ} (hd : bound ≤ estimate o c a b) :
    atV (present c a bound) (address c (o.block b)).id = true := by
  rw [valid,Bool.and_eq_true] at ha
  obtain ⟨hi,hj,_⟩ := M.reduce_chart ha.1 b hb
  rw [present,atV_ofFn _ hi]
  exact possible_of_slot hj hd

variable [BEq E] [LawfulBEq E]

theorem row_sound (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hx : xs = options o radius) (ht : 0 < target) (hb : o.col b = 0)
    (hy : Minimal o ps y) (hd : target ≤ M.len y)
    (he : o.mul (get ps (o.col y)).build (o.inv b) = y)
    (hl : target - (get ps (o.col y)).word.length ≤ estimate o c a b)
    (h : testRow o ps xs c a keys target (get ps (o.col y)).word.length
      (o.block b) (get ps (o.col y)) (o.row b) = true) : M.Named keys y := by
  have fail {d : ℕ} (hs : solves o ps xs c a y (target-1) d = true) : False := by
    have := M.solves_sound ha hp hx hs
    omega
  simp only [testRow, Bool.or_eq_true,decide_eq_true_eq,M.join_eta hb,he] at h
  rcases h with h|((((h|h)|h)|h)|h)
  · exact (hl.not_gt h).elim
  · exact (hy.2.1.not_gt h).elim
  · exact (fail h).elim
  · exact M.exceptional_named h
  · exact (fail h).elim
  · exact (fail h).elim

theorem band_sound (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hx : xs = options o radius) (ht : 0 < target) (hb : o.col b = 0)
    (hy : Minimal o ps y) (hn : o.normal (o.col y) = o.col y) (hd : target ≤ M.len y)
    (he : o.mul (get ps (o.col y)).build (o.inv b) = y)
    (hl : target - (get ps (o.col y)).word.length ≤ estimate o c a b)
    (hu : permutes k q u = true)
    (hc : band o ps xs c a keys target split (get ps (o.col y)).word.length = true) :
    M.Named keys y := by
  let t := (get ps (o.col y)).word.length
  have hm : o.col y ∈ candidates o ps t := by
    simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    exact ⟨M.col_lt y,hn,rfl⟩
  let i := u * o.block b % blocks k q
  have hi : i < blocks k q := Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _))
  have hi' : permute k q i = o.block b := eq_of_beq (all_spec hu _ (M.block_lt b))
  rw [band] at hc
  have hf := Slices.spec hc i (Nat.zero_le _) (by simpa using hi)
  rw [hi',inspect,M.present_of_high ha hb hl,Bool.not_true,Bool.false_or] at hf
  have h1 := List.all_eq_true.mp hf _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have h2 := List.all_eq_true.mp h1 (o.row b) (M.groups_mem hy hb he)
  exact M.row_sound ha hp hx ht hb hy hd he hl h2

include M in
theorem cover_of_bands (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hx : xs = options o radius) (ht : 0 < target)
    (hv : all (good o ps radius) (count k q) = true) (hu : permutes k q u = true)
    (bands : ts.all (band o ps xs c a keys target split) = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts) :
    Covers (k+1) (q+1) target keys := by
  intro g hg
  by_contra hn
  have hn' : ¬M.Named keys (M.pack g) := by simpa only [Named,M.restore] using hn
  obtain ⟨y,hy,hny,hcol,hmin⟩ := M.least_uncovered hv (b := M.pack g) (by rwa [M.restore]) hn'
  let p := get ps (o.col y)
  obtain ⟨hc,htop,_⟩ := good_spec (all_spec hv _ (M.col_lt y))
  obtain ⟨r,hr,her⟩ := M.enc.split_off_column p.build y hc
  let b := o.inv r
  have hb : o.col b = 0 := M.inv_zero hr
  have he : o.mul p.build (o.inv b) = y := by unfold b; rw [M.inv_twice]; exact her
  have hl : target - p.word.length ≤ estimate o c a b := by
    have hh := M.subgroup_bound ha b hb
    have hw : M.len p.build ≤ p.word.length := (M.plan_cost hp _).1
    have hd : M.len (o.mul p.build (o.inv b)) ≤ M.len p.build + M.len (o.inv b) :=
      M.enc.len_mul _ _
    rw [M.len_inv,he] at hd
    have hy' : target ≤ M.len y := hy.1
    omega
  have hl' : target ≤ cap + p.word.length :=
    Nat.sub_le_iff_le_add.mp (hl.trans (M.estimate_le ha b hb))
  exact hny (M.band_sound ha hp hx ht hb hmin hcol hy.1 he hl hu
    (List.all_eq_true.mp bands _ (range _ hl' htop)))

include M in
theorem cover_of_check (ha : valid o (chart o) (generate o (chart o) cap) cap = true)
    (ht : 0 < target)
    (hc : check o cap target radius split u keys ts = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts) :
    Covers (k+1) (q+1) target keys := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at hc
  exact M.cover_of_bands ha rfl rfl ht hc.1.1 hc.1.2 hc.2 range

end Model

end UnitriangularModularDiameter.Exact.Frames
