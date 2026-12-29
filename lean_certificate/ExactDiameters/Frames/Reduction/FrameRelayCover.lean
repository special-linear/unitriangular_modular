module

public import ExactDiameters.Frames.Reduction.FrameMask
public import ExactDiameters.Frames.Reduction.FrameRelayOrbit

/-! # Completeness of the masked row search -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q target radius split cap t u : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {b y : E} {c : Chart} {a : ByteArray} {last : Last E}
    {visit : Visit k E} {f : E → Bool} {ts : List ℕ} (M : Model o)

include M in
theorem reaches_row (ha : valid o c a cap = true) (hu : permutes k q u = true)
    (ht : (get ps (o.col y)).word.length = t)
    (he : o.mul (get ps (o.col y)).build (o.inv b) = y) (hb : o.col b = 0)
    (hy : Minimal o ps y) (hn : o.normal (o.col y) = o.col y)
    (hl : target - t ≤ estimate o c a b)
    (hx : ∀ b y, last b y = o.col (o.mul b y))
    (h : sweep o ps c a last visit split target t = true) :
    visit (o.inv (o.join (o.block b) 0)) (get ps (o.col y)) (o.block b) (o.row b) = true := by
  let p := get ps (o.col y)
  let z := active c a (target-t) (o.block b) (width k q)
  have hz : z.testBit (o.row b) = true := active_hit (M.row_lt b) hl
  have hnz : z ≠ 0 := by intro h; simp [h] at hz
  have hm : o.col y ∈ candidates o ps t := by
    simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    exact ⟨M.col_lt y,hn,ht⟩
  let i := u * o.block b % blocks k q
  have hi : i < blocks k q := Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _))
  have hi' : permute k q i = o.block b := eq_of_beq (all_spec hu _ (M.block_lt b))
  rw [sweep] at h
  have hf := Slices.spec h i (Nat.zero_le _) (by simpa using hi)
  rw [hi'] at hf
  dsimp only [inspect] at hf
  rw [M.present_of_high ha hb hl,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,beq_iff_eq] at hf
  have hx' := List.all_eq_true.mp (hf.resolve_left hnz) _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  simp only [select,hx,Bool.or_eq_true,beq_iff_eq] at hx'
  let js := z &&& atV (gate o ps p) (tail o p (o.block b))
  have hj : js.testBit (o.row b) = true := by
    unfold js
    rw [Nat.testBit_and,hz,Bool.true_and,
      gate_eq (M.tail_lt _ _)]
    exact asMask_hit (M.groups_mem hy hb he)
  have hs : scan (visit (o.inv (o.join (o.block b) 0)) p (o.block b)) 0
      (words (width k q)) js = true :=
    hx'.resolve_left (show js ≠ 0 by intro h; simp [h] at hj)
  simpa only [Nat.zero_add] using scan_sound hs hj

def VisitSound (ps : Plans k q E) (target : ℕ) (f : E → Bool) (visit : Visit k E) :=
  ∀ y b, o.col b = 0 → Minimal o ps y → target ≤ M.len y →
    o.mul (get ps (o.col y)).build (o.inv b) = y →
    visit (o.inv (o.join (o.block b) 0)) (get ps (o.col y)) (o.block b) (o.row b) = true →
    restore o f y = true

theorem upper_tail {bound : ℕ} (ht : target ≤ bound) (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hv : all (good o ps radius) (count k q) = true) (hu : permutes k q u = true)
    (hs : AllSigns M) (hx : ∀ b y, last b y = o.col (o.mul b y))
    (hf : VisitSound M ps bound f visit)
    (bands : ts.all (sweep o ps c a last visit split target) = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts)
    (g : E) (hg : bound ≤ M.len g) : f g = true := by
  apply seen_sound M hs
  by_contra hn
  obtain ⟨y,hy,hny,hcol,hmin⟩ := least M hv hg hn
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
  exact hny (seen_self M (hf y b hb hmin hy he he'))

end UnitriangularModularDiameter.Exact.Frames.Relay
