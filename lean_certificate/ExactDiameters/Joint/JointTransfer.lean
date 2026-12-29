module

public import FrameStage
public import ExactDiameters.Frames.Reduction.FramePrice
public import JointGrid
public import ExactDiameters.Joint.JointCore
public import ExactDiameters.Frames.Reduction.FrameGrid
public import JointRange
public import ExactDiameters.Frames.Transfer.AlternateTransfer

/-! # Certifying the precomputed reductions on both boundaries -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Stages

set_option autoImplicit false

variable {k q t n bound cap radius : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {b y : E} {c : Chart} {a : ByteArray} {u : Arithmetic E}
    {h : Joint.Search} {f : E → Bool} (M : Model o)

def Verified (o : Ops k q E) (d : E) (v : Trial k E) :=
  v.act = d ∧ ∀ x ∈ v.cuts, o.col x.clear = 0 ∧
    ∃ w : Path k, x.cost = w.length ∧ x.clear = o.mul (run o w) d

theorem verify_entry [BEq E] (p : Lift k E) (r : ℕ) :
    Verified o (delta o p r) (entry o ps h n p r) := by
  unfold entry
  split
  · refine ⟨rfl,?_⟩
    intro x hx
    obtain ⟨i,_,he⟩ := List.mem_filterMap.mp (compressed hx)
    simp only [offerWord] at he
    split at he
    · obtain rfl := Option.some.inj he
      exact ⟨eq_of_beq (by assumption),_,rfl,rfl⟩
    contradiction
  exact ⟨rfl,by simp⟩

theorem cuts_sound (ha : valid o c a cap = true) (hu : Agrees o u)
    {d b y : E} {v : Trial k E} (hb : o.col b = 0) (he : u.mul d b = y)
    (hv : Verified o d v)
    (hc : v.cuts.any (fun x => decide (x.cost + value u c a x.clear b < bound)) = true) :
    M.len y < bound := by
  obtain ⟨x,hx,hs⟩ := List.any_eq_true.mp hc
  obtain ⟨hz,w,hw,heq⟩ := hv.2 x hx
  have he' : o.mul x.clear b = o.mul (run o w) y := by
    apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
    rw [heq,← he,hu.mul,M.product,M.product,M.product,M.product,mul_assoc]
  have hl := M.subgroup_bound ha _ (M.mul_zero hz hb)
  have hc : M.len y ≤ M.len (run o w) + M.len (o.mul (run o w) y) := M.enc.undo_le _ _
  have hw' := M.run_le w
  rw [decide_eq_true_eq,value,hu.block,hu.row,hw] at hs
  change w.length + estimate o c a (o.mul x.clear b) < bound at hs
  rw [he'] at hl hs
  omega

theorem early_sound [BEq E] (ha : valid o c a cap = true)
    (hp : all (good o ps radius) (count k q) = true) (hu : Agrees o u)
    (hb : o.col b = 0) (hy : bound ≤ M.len y)
    (he : o.mul (get ps (o.col y)).build (o.inv b) = y)
    (hs : early o u ps c a bound f (stage o ps h n t)
      (o.inv (o.join (o.block b) 0)) (get ps (o.col y)) (o.block b) (o.row b) = true) :
    visit o ps u f (o.inv (o.join (o.block b) 0)) (get ps (o.col y)) (o.block b) (o.row b) = true := by
  obtain ⟨hc,_⟩ := good_spec (all_spec hp _ (M.col_lt y))
  rw [early,stage,atV_ofFn _ (M.col_lt _)] at hs
  simp only [hc] at hs
  split at hs
  · exact hs
  · rename_i l hl
    split at hl <;> try contradiction
    obtain rfl := Option.some.inj hl
    simp only [atV_ofFn _ (M.row_lt b),Bool.or_eq_true] at hs
    have hv := verify_entry (o := o) (ps := ps) (h := h) (n := n) (get ps (o.col y)) (o.row b)
    rcases hs with hs|hs
    · exact (hy.not_gt (cuts_sound M ha hu (M.inv_zero (M.col_join _ _))
        ((delta_product M hu hb _).trans he) hv hs)).elim
    rw [hv.1] at hs
    rw [visit,Bool.or_eq_true]
    exact hs

end UnitriangularModularDiameter.Exact.Frames.Relay.Stages

end

/-! ## Cost of a signed lift with a prescribed inverse row -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

open Cluster

variable {k q t cap target n i j : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic E} {r : Coordinates E F}
    {w : Center.Interior E F} {b : E} {y : F} {h : Search}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z) {c : Chart} {a : ByteArray}

theorem cutAt_sound [BEq F] [LawfulBEq F] {f : Path (k+1)} {g : F} {l : Cut k E}
    (h : cutAt o z w g f = some l) :
    o.col l.clear = 0 ∧ N.len (run z f) ≤ l.cost ∧ z.mul (run z f) g = w.frame 0 l.clear := by
  rw [cutAt] at h
  split at h
  · next hv =>
      simp only [Bool.and_eq_true,beq_iff_eq] at hv
      cases h
      exact ⟨hv.1,N.run_le _,hv.2⟩
  contradiction

theorem price_sound {g v : F} [BEq E] [BEq F] [LawfulBEq F] (hw : Center.Lawful M N w)
    (hu : Agrees o u) (hd : valid o c a cap = true)
    (hg : z.mul g (w.frame 0 (w.core v)) = y)
    (hs : drops u c a target (cuts o z w h g n) (w.core v) = true) :
    N.len y < target := by
  obtain ⟨l,hl,hh⟩ := List.any_eq_true.mp hs
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp (compressed hl)
  let f := trail k (q+1) h (point z g) i
  obtain ⟨hz,hc,he⟩ := cutAt_sound N hi
  have ha := Center.cheaper M hu hd hz (hw.core v)
    (show value u c a l.clear (w.core v) + l.cost < target by
      rw [Nat.add_comm]; exact of_decide_eq_true hh)
  have hm := hw.cost _ (M.mul_zero hz (hw.core v))
  have eq : z.mul (run z f) y = w.frame 0 (o.mul l.clear (w.core v)) := by
    rw [← hw.left,← he]
    apply Function.LeftInverse.injective (show Function.LeftInverse N.pack N.decode from N.encode)
    rw [N.product,N.product,N.product,mul_assoc,
      ← N.product g (w.frame 0 (w.core v)),hg]
  have hl : N.len y ≤ N.len (run z f) + N.len (z.mul (run z f) y) := N.enc.undo_le _ _
  rw [eq] at hl
  change N.len (run z f) ≤ l.cost at hc
  omega

/-- Reinserting the first row in a matrix with zero final column. -/
def Reassemble (z : Ops (k+1) q F) (w : Center.Interior E F) :=
  ∀ v, z.col v = 0 →
    z.mul (w.frame 0 (w.core v)) (z.join 0 (z.row v)) = v

theorem base_mul (hw : Center.Lawful M N w) (hz : w.frame 0 o.zero = z.zero)
    (hr : Laws o z w r) (ha : Reassemble (k := k) z w) {v : F} (hv : z.col v = 0)
    (x : Offer F) :
    z.mul (base z x (z.row v)) (w.frame 0 (w.core (z.inv v))) =
      z.mul x.build (z.inv v) := by
  rw [hr.inverse,← frame_inv M N hw hz,base]
  apply Function.LeftInverse.injective (show Function.LeftInverse N.pack N.decode from N.encode)
  rw [N.product,N.product,N.product,N.inverse,N.inverse,N.inverse,mul_assoc,
    ← mul_inv_rev,← N.product,ha v hv]

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint

end

/-! ## Soundness of testing a grouped row with shared cut costs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

open Cluster

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {w : Center.Interior E F} {a : ByteArray} {c : Chart} {l : Coordinates E F}
    {h : Search} {n : ℕ} {u' : Arithmetic E}

theorem grouped [BEq E] [BEq F] [LawfulBEq F] {x : Offer F} {xs : List (Offer F)} {v : F}
    (hw : Center.Lawful M N w) (hz : w.frame 0 o.zero = z.zero)
    (hg : Laws o z w l) (rejoin : Reassemble (k := k) z w)
    (hdist : valid o c a cap = true) (hu' : Agrees o u')
    (hh : target ≤ N.len (z.mul x.build (z.inv v)))
    (hu : Agrees z u) (hv : z.col v = 0) (hn : o.normal (z.row v) = z.row v)
    (hx : x ∈ xs) (ha : x.reverse = z.mirror x.back) (hb : x.face = z.mirror x.build)
    (hr : x.cost ≤ (get ps (z.col (z.mirror (z.mul v x.back)))).score)
    (hi : x.cost ≤ (get ps (z.col (z.mul v x.back))).score)
    (hj : x.cost ≤ (get ps (z.col (z.mirror (z.mul x.build (z.inv v))))).score)
    (hl : ((sectionAt o z u ps xs (z.row v)).map (expand o z w h n (z.row v))).all
      (group u' u ps c a target accept v (z.inv v) (z.mirror (z.inv v))
        (w.core (z.inv v))) = true) :
    accept (z.mul x.build (z.inv v)) = true := by
  simp only [sectionAt,hn,beq_self_eq_true,↓reduceIte] at hl
  have he : x ∈ xs.filter (fun y =>
      decide (y.cost ≤ (get ps (u.col y.reverse (z.mirror (z.join 0 (z.row v))))).score)) := by
    refine List.mem_filter.mpr ⟨hx,?_⟩
    rw [decide_eq_true_eq,ha,hu.col,← mirror_mul N,N.inverse_row hv]
    exact hr
  obtain ⟨d,hd,hdc,hdf,hx'⟩ := in_bucket z.col Offer.back Offer.cost he
  obtain ⟨e,he,hec,hef,hx''⟩ := in_bucket z.col Offer.face Offer.cost hx'
  have hm := List.mem_map_of_mem (f := fun b =>
    (⟨b.sample,b.floor,buckets z.col Offer.face Offer.cost b.members⟩ : Block F)) hd
  have hl' := List.all_eq_true.mp hl _ (List.mem_map_of_mem (f := expand o z w h n (z.row v)) hm)
  simp only [expand,group,hu.col,col_law N hdc,Bool.or_eq_true,decide_eq_true_eq] at hl'
  have h' := List.all_eq_true.mp (hl'.resolve_left (hdf.trans hi).not_gt) _
    (List.mem_map_of_mem (f := fun b =>
      (⟨b.sample,b.floor,b.members.map (tag o z w h n (z.row v))⟩ :
        Bucket F (Proposal k E F))) he)
  rw [mirror_mul N,← hb] at hj
  simp only [col_law N hec,Bool.or_eq_true,decide_eq_true_eq] at h'
  have h'' := List.all_eq_true.mp (h'.resolve_left (hef.trans hj).not_gt) _
    (List.mem_map_of_mem (f := tag o z w h n (z.row v)) hx'')
  simp only [tag,hu.mul,Bool.or_eq_true] at h''
  rcases h'' with ((h₁|h₂)|h₃)|h₄
  · exact (hi.not_gt (of_decide_eq_true h₁)).elim
  · exact (hj.not_gt (of_decide_eq_true h₂)).elim
  · exact (hh.not_gt (price_sound M N hw hu' hdist (base_mul M N hw hz hg rejoin hv x) h₃)).elim
  exact h₄

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint

end

/-! ## Restoring all the signs after testing the canonical inverse row -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

open Cluster

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {w : Center.Interior E F} {a : ByteArray} {c : Chart} {l : Coordinates E F}
    {h : Search} {n : ℕ} {u' : Arithmetic E}

theorem check_row [BEq E] [BEq F] [LawfulBEq F] (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N)
    (hl : Compatible o z r) (hu : Agrees z u) (hs : stable z ps = true)
    (hw : Center.Lawful M N w) (hz : w.frame 0 o.zero = z.zero)
    (hg : Laws o z w l) (rejoin : Reassemble (k := k) z w)
    (hdist : valid o c a cap = true) (hu' : Agrees o u')
    (ha : Recognizes N target keys accept)
    (hsuccess : checkRow o z w u' u r ps c a target accept (groups o z w u ps t h n) b = true) :
    ∀ i < signs k, Covered N r ps target keys t (o.flip i b) := by
  intro i hi y hy hn hmin ht he
  let j := atV (groups o z w u ps t h n).signs (z.row (r.embed b))
  let v := r.embed (o.flip j b)
  rw [checkRow,Bool.and_eq_true,decide_eq_true_eq] at hsuccess
  have hj : j < signs k := hsuccess.1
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
      (atV (groups o z w u ps t h n).rows (z.row v)).all
        (group u' u ps c a target accept v (z.inv v) (z.mirror (z.inv v)) (w.core (z.inv v))) = true := by
    have hh := hsuccess.2
    rw [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at hh
    refine ⟨hh.1,?_⟩
    rcases hh.2 with he'|he'
    · change (atV (groups o z w u ps t h n).rows (z.row v)).isEmpty = true at he'
      rw [List.isEmpty_iff.mp he']
      rfl
    exact he'
  have hb := hv'.2
  simp only [groups,atV_ofFn _ (N.row_lt v)] at hb
  have hcost : target ≤ N.len (z.mul x.build (z.inv v)) := by rw [h1]; exact hx.1
  refine grouped M N hw hz hg rejoin hdist hu' hcost hu (hr.zero _) hv'.1 (offer_mem N hs' hn ht) rfl rfl ?_ ?_ ?_ hb
  · rw [h2,same_row_score N hc' hs hss]
    exact hmin.2.2
  · rw [h2,same_score N hs hss]
    exact hmin.1
  · rw [h1,same_row_score N hc' hs hss]
    exact hmin.2.1

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint

end

/-! ## Restoring every required column cost after a combined test -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

open Cluster

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {threshold base first layers undo : ℕ} {a : ByteArray} {c : Chart}
    {small : Plans k q E} {sel : Visit k E} {ts : List ℕ}
    {v : Arithmetic E} {passed : E → Bool} {ws : Paths k q E} {limit : ℕ}

    {w : Center.Interior E F} {l : Coordinates E F}
    {h : Search} {n depth j : ℕ} {d : Data k q E F} {times : List ℕ}

/-- Only the length bound on `b` forces the signed-lift branch. -/
theorem lifts_of_long (hh : Correct M N d base first radius undo) (hv : Agrees o v)
    {tests : List (ℕ × (E → Bool))} {f : E → Bool}
    {floor : ℕ} (hm : (j,f) ∈ tests) (hfloor : floor ≤ j) (hb : j ≤ M.len b)
    (hs : tryLifts o v d depth floor tests b = true) :
    f b = true := by
  rcases Bool.or_eq_true_iff.mp hs with hs|hs
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
    rcases hs with ⟨hl,ha|ha⟩
    · have := fast_cost M N hh hv _ _ ha
      omega
    · have := close_bound M hh.valid hv hh.inner depth _ _ ha
      omega
  have ha := List.all_eq_true.mp hs _ hm
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ha
  rcases ha with ⟨hl,ha|ha⟩|ha
  · have := fast_cost M N hh hv _ _ ha
    omega
  · have := close_bound M hh.valid hv hh.inner 1 _ _ ha
    omega
  exact ha

theorem range_handled [BEq E] [BEq F] [LawfulBEq F] (hh : Correct M N d base first radius undo)
    (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N) (hl : Compatible o z r)
    (hv : Agrees o v) (hu : Agrees z u) (hm : Ceiling M cap)
    (hw : Center.Lawful M N w) (hz : w.frame 0 o.zero = z.zero)
    (hg : Laws o z w l) (rejoin : Reassemble (k := k) z w)
    (ho : (q+1)%2 ≠ 0) (hrv : Alternates.Respects o)
    (ht : 0 < target) (hth : j ≤ t)
    (hband : range o z w v u r d cap target t limit layers depth keys times ts h n = true)
    (hall : ∀ i, target-t ≤ base+i → i ≤ first → i ∈ ts) (hin : j = t ∨ j ∈ times) :
    Handled z N d.outer target keys j := by
  let accept := conclude o z v u r d cap target keys
  have hacc : Recognizes N target keys accept :=
    conclude_sound M N hh hr hv hu hm (fun h => (ho h).elim) ht
  let front := extended o z w v u r target d cap keys t h n
  let ts' := front :: tests o z v u r d cap target keys times
  have applyRows (inspect : E → Bool)
      (sound : ∀ a, inspect a = true → ∀ i < signs k,
        Covered N r d.outer target keys j (o.flip i a))
      (mem : (target-j,Cluster.test o inspect) ∈ ts') : Handled z N d.outer target keys j := by
    let f := tryLifts o v d depth (target-t) ts'
    let h' := Joint.prepare k (q+1) 24
    let scanAt := fun i => Stages.early o v d.small d.chart d.labels (target-t) f
      (Stages.stage o d.small h' (min 4 n) i)
    refine Alternates.transfer_rows M N (passed := f) (scanAt := scanAt)
      (limit := limit) (layers := layers) (ts := ts)
      hr hc hh.large hh.largeGood sound hh.small hh.smallGood hh.perm hh.valid
      hv hh.inner hrv ?_ hband hall (by omega) ?_
    · intro i y b hb hy he hs
      exact Stages.early_sound M hh.valid hh.smallGood hv hb hy he hs
    intro b hb hf
    exact lifts_of_long M N hh hv mem (floor := target-t) (by omega) hb hf
  rcases hin with rfl|hin
  · refine applyRows (checkRow o z w v u r d.outer d.chart d.labels target accept
      (groups o z w u d.outer j h n)) ?_ List.mem_cons_self
    intro b hb
    exact check_row M N hr hc hc' hl hu hh.stable hw hz hg rejoin hh.valid hv hacc hb
  refine applyRows (Cluster.testRow o z u r d.outer accept (Cluster.index o z u d.outer j)) ?_ ?_
  · intro b hb
    exact Cluster.test_row M N hr hc hc' hl hu hh.stable hacc hb
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hin,rfl⟩)

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint

end
