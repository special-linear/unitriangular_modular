module

public import FrameRank
public import ExactDiameters.Frames.Reduction.FrameSigns

/-! # Breaking ties with the row and the inner block -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q target radius split cap t u : ℕ} {E : Type} {o : Ops k q E} {ps : Plans k q E}
    {b y : E} {c : Chart} {a : ByteArray} {last : Last E} {visit : Visit k E}
    {f : E → Bool} {ts : List ℕ} (M : Model o)

def rank (o : Ops k q E) (x : E) := o.row x * blocks k q + o.block x

include M in
theorem decreased (hn : o.normal (o.col y) = o.col y) (h : skip o (ranking o) y = true) :
    ∃ i < signs k, o.col (o.flip i y) = o.col y ∧ rank o (o.flip i y) < rank o y := by
  simp only [skip,ranking,atV_ofFn _ (M.col_lt y),hn,beq_self_eq_true,
    ↓reduceIte,atV_ofFn _ (M.row_lt y),classify] at h
  have fix (i) (hi : i ∈ stabilizer o (o.col y)) : i < signs k ∧ o.col (o.flip i y) = o.col y := by
    simpa only [stabilizer,List.mem_filter,List.mem_range,beq_iff_eq,M.flip_col] using hi
  by_cases hsm : (stabilizer o (o.col y)).any (fun s =>
      decide (o.row (o.flip s (o.join 0 (o.row y))) < o.row y)) = true
  · obtain ⟨i,hi,hu⟩ := List.any_eq_true.mp hsm
    rw [M.flip_row,decide_eq_true_eq] at hu
    refine ⟨i,(fix _ hi).1,(fix _ hi).2,?_⟩
    have hh := Nat.mul_le_mul_right (blocks k q) (Nat.succ_le_of_lt hu)
    rw [Nat.succ_mul] at hh
    unfold rank
    have := M.block_lt (o.flip i y)
    omega
  · simp only [hsm] at h
    obtain ⟨i,hi,hu⟩ := List.any_eq_true.mp h
    obtain ⟨hi,hj⟩ := List.mem_filter.mp hi
    rw [Bool.and_eq_true,M.flip_row,beq_iff_eq] at hj
    refine ⟨i,(fix _ hi).1,(fix _ hi).2,?_⟩
    rw [rank,rank,hj.2]
    exact Nat.add_lt_add_left (of_decide_eq_true hu) _

/-- Among uncovered matrices choose a minimum column score. Among
normalized matrices at that score choose the least row and block. -/
theorem least_rank (hv : all (good o ps radius) (count k q) = true)
    (hb : target ≤ M.len b) (hn : ¬Seen M f b) :
    ∃ y : E, target ≤ M.len y ∧ ¬Seen M f y ∧
      o.normal (o.col y) = o.col y ∧ Minimal o ps y ∧ skip o (ranking o) y = false := by
  classical
  let score (x : E) := (get ps (o.col x)).score
  have ex : ∃ t, ∃ x, M.len x = M.len b ∧ ¬Seen M f x ∧ score x = t :=
    ⟨_,b,rfl,hn,rfl⟩
  obtain ⟨x,hx,hxn,hp⟩ := Nat.find_spec ex
  obtain ⟨_,_,hs,hu,s,hs',he⟩ := good_spec (all_spec hv _ (M.col_lt x))
  have he' : o.col (o.flip s x) = o.normal (o.col x) := (M.flip_col s x).symm.trans he
  have ex' : ∃ r, ∃ y, M.len y = M.len b ∧ ¬Seen M f y ∧ score y = Nat.find ex ∧
      o.normal (o.col y) = o.col y ∧ rank o y = r := by
    refine ⟨_,o.flip s x,(M.len_flip s hs' x).trans hx,fun h => hxn (seen_flip M hs' h),
      ?_,?_,rfl⟩
    · unfold score; rw [he', ← hs]; exact hp
    · rw [he',hu]
  obtain ⟨y,hy,hyn,hy',hnorm,hr⟩ := Nat.find_spec ex'
  have best (z : E) (h : M.len z = M.len y) (hnz : ¬Seen M f z) :
      score y ≤ score z := by
    rw [hy']
    exact Nat.find_min' ex ⟨z,h.trans hy,hnz,rfl⟩
  refine ⟨y,?_,hyn,hnorm,⟨?_,?_,?_⟩,?_⟩
  · rwa [hy]
  · exact best _ (M.len_inv y) (fun h => hyn (seen_inv M h))
  · exact best _ (M.len_mirror y) (fun h => hyn (seen_mirror M h))
  · exact best _ ((M.len_mirror _).trans (M.len_inv y))
      (fun h => hyn (seen_inv M (seen_mirror M h)))
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,hi,he,hlt⟩ := decreased M hnorm h
    rw [hr] at hlt
    refine hlt.not_ge (Nat.find_min' ex' ⟨o.flip i y,(M.len_flip i hi y).trans hy,
      fun h => hyn (seen_flip M hi h),?_,?_,rfl⟩)
    · unfold score; rw [he]; exact hy'
    · rwa [he]

theorem ranked_tail {bound : ℕ} (ht : target ≤ bound) (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hv : all (good o ps radius) (count k q) = true) (hu : permutes k q u = true)
    (hs : AllSigns M) (hx : ∀ b y, last b y = o.col (o.mul b y))
    (hf : ∀ y b, o.col b = 0 → Minimal o ps y → bound ≤ M.len y →
      o.mul (get ps (o.col y)).build (o.inv b) = y → skip o (ranking o) y = false →
      visit (o.inv (o.join (o.block b) 0)) (get ps (o.col y)) (o.block b) (o.row b) = true →
      restore o f y = true)
    (bands : ts.all (sweep o ps c a last visit split target) = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts)
    (g : E) (hg : bound ≤ M.len g) : f g = true := by
  apply seen_sound M hs
  by_contra hn
  obtain ⟨y,hy,hny,hcol,hmin,hskip⟩ := least_rank M hv hg hn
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
    omega
  have hl' : target ≤ cap + p.word.length :=
    Nat.sub_le_iff_le_add.mp (hl.trans (M.estimate_le ha b hb))

  have he' := reaches_row M ha hu rfl he hb hmin hcol hl hx
    (List.all_eq_true.mp bands _ (range _ hl' htop))
  exact hny (seen_self M (hf y b hb hmin hy he hskip he'))

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
