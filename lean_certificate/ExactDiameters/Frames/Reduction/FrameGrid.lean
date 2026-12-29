module

public import ExactDiameters.Frames.Reduction.FrameBucket
public import ExactDiameters.Frames.Reduction.FrameSigns

/-! # Combined tests for all signs of a residual -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)

def Compatible (o : Ops k q E) (z : Ops (k+1) q F) (r : Link E F) :=
  ∀ s < signs k, ∀ b, r.embed (o.flip s b) = z.flip s (r.embed b)

def Covered (r : Link E F) (ps : Plans (k+1) q F) (target : ℕ) (keys : List ℕ)
    (t : ℕ) (b : E) :=
  ∀ y, High target (N.decode y) → z.normal (z.col y) = z.col y → Minimal z ps y →
    (get ps (z.col y)).word.length = t →
    z.mul (get ps (z.col y)).build (z.inv (r.embed b)) = y → N.Named keys y

include N in
theorem offer_mem [BEq F] [LawfulBEq F] {s : ℕ} (hs : s < signs k)
    (hn : z.normal (z.col y) = z.col y) (ht : (get ps (z.col y)).word.length = t) :
    offer z (get ps (z.col y)) s ∈ offers z ps t := by
  rw [offers,List.mem_mergeSort]
  apply List.mem_flatMap.mpr
  refine ⟨z.col y,?_,List.mem_map.mpr ⟨z.flip s (get ps (z.col y)).build,
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩),rfl⟩⟩
  simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  exact ⟨N.col_lt _,hn,ht⟩

include N in
theorem same_score (hs : stable z ps = true) {s : ℕ} (hi : s < signs (k+1)) (v : F) :
    (get ps (z.col (z.flip s v))).score = (get ps (z.col v)).score := by
  have hx := all_spec hs _ (N.col_lt v)
  have he := eq_of_beq (all_spec hx s hi)
  rwa [N.flip_col] at he

theorem same_row_score (hc : AllSigns N) (hs : stable z ps = true)
    {s : ℕ} (hi : s < signs (k+1)) (v : F) :
    (get ps (z.col (z.mirror (z.flip s v)))).score = (get ps (z.col (z.mirror v))).score := by
  obtain ⟨j,hj,h⟩ := flip_mirror N hc hi v
  rw [h,same_score N hs hj]

theorem test_row [BEq F] [LawfulBEq F] (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N)
    (hl : Compatible o z r) (hu : Agrees z u) (hs : stable z ps = true)
    (ha : Recognizes N target keys accept)
    (h : testRow o z u r ps accept (index o z u ps t) b = true) :
    ∀ i < signs k, Covered N r ps target keys t (o.flip i b) := by
  intro i hi y hy hn hmin ht he
  let j := atV (index o z u ps t).signs (z.row (r.embed b))
  let v := r.embed (o.flip j b)
  rw [testRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have hj : j < signs k := h.1
  obtain ⟨s,hs',hsj⟩ := flip_pair M hc hi hj b
  have hss : s < signs (k+1) := by
    unfold signs at hs' ⊢
    rw [pow_succ]
    omega
  have hv : z.flip s (r.embed (o.flip i b)) = v := by
    rw [← hl s hs',← hsj,flip_twice M hs']
  let p := get ps (z.col y)
  let x := offer z p s
  have h1 : z.mul x.build (z.inv v) = z.flip s y := by
    change z.mul (z.flip s p.build) (z.inv v) = _
    rw [← hv,flip_inv N hss,flip_mul N hss,he]
  have h2 : z.mul v x.back = z.flip s (z.inv y) := by
    change z.mul v (z.inv (z.flip s p.build)) = _
    rw [← hv,flip_inv N hss,flip_mul N hss,← N.inv_product (p := p) he]
  have hx : High target (N.decode (z.flip s y)) := by
    have := N.len_flip s hss y
    unfold Model.len at this
    rwa [High,this]
  apply N.named_flip hss
  apply ha _ hx
  rw [← h1]
  have hv' : o.normal (z.row v) = z.row v ∧
      (atV (index o z u ps t).rows (z.row v)).all
        (testBlock u ps accept v (z.inv v) (z.mirror (z.inv v))) = true := by
    have hh := h.2
    rw [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at hh
    refine ⟨hh.1,?_⟩
    rcases hh.2 with he'|he'
    · change (atV (index o z u ps t).rows (z.row v)).isEmpty = true at he'
      rw [List.isEmpty_iff.mp he']
      rfl
    exact he'
  have hb := hv'.2
  simp only [index,atV_ofFn _ (N.row_lt v)] at hb
  refine test_section N hu (hr.zero _) hv'.1 (offer_mem N hs' hn ht) rfl rfl ?_ ?_ ?_ hb
  · rw [h2,same_row_score N hc' hs hss]
    exact hmin.2.2
  · rw [h2,same_score N hs hss]
    exact hmin.1
  · rw [h1,same_row_score N hc' hs hss]
    exact hmin.2.1

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
