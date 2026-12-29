module

public import ExactDiameters.Six.Chart.FoldedProcess

/-! # Completeness of the column and row tests in size six -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

variable {q cap target radius split : ℕ} {a : ByteArray} {c : Chart} {ps : Plans q}
    {b y : E q} {keys ts : List ℕ}

theorem band_sound (ha : valid q c a cap = true) (hp : ps = plans q radius)
    (hq : q+1 ≤ 64) (ht : 0 < target) (hb : col b = 0)
    (hy : Minimal ps y) (hn : normal q (col y) = col y) (hd : target ≤ len y)
    (he : mul (get ps (col y)).build (inv b) = y)
    (hel : eligible q c a target (get ps (col y)).first.length (block b) (row b) = true)
    (hc : band ps c a keys target radius split (get ps (col y)).first.length = true) :
    Named keys y := by
  let t := (get ps (col y)).first.length
  let rad := radii q radius
  let xs := (candidates ps t).map (prepare ps rad)
  let x := prepare ps rad (col y)
  have hx : x ∈ xs := by
    refine List.mem_map.mpr ⟨col y,?_,rfl⟩
    simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    exact ⟨col_lt y,hn,rfl⟩
  rw [band, Bool.and_eq_true] at hc
  have hc' := Slices.spec hc.2 (block b) (Nat.zero_le _) (by simpa using block_lt b)
  have hg := gate_hit (x := x) (c := c) (rad := rad) hq rfl hb hy he
  have hm := mask_hit (x := x) (rad := rad) rfl hb hy he
  have hrw := row_tested hc' (row_lt b) hel hx (Bits.ne_zero hg.2) hm
  exact row_finish ha hp hq ht hb (rad := rad) rfl hy hd he (List.all_eq_true.mp hc.1 _ hx) hrw

theorem cover_of_bands (ha : valid q c a cap = true) (hp : ps = plans q radius)
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (hv : every (good ps radius) (count q) = true)
    (bands : ∀ t, target ≤ cap+t → t ≤ radius → band ps c a keys target radius split t = true) :
    Covers 5 (q+1) target keys := by
  intro g hg
  by_contra hn
  have hn' : ¬Named keys (pack g) := by simpa only [Named, decode_pack] using hn
  obtain ⟨y,hy,hny,hcol,hmin⟩ := least_uncovered hv (b := pack g) (by rwa [decode_pack]) hn'
  let p := get ps (col y)
  obtain ⟨hc,htop,hs,_⟩ := good_spec (every_spec hv _ (col_lt y))
  obtain ⟨r,hr,her⟩ := (model q).split_off_column p.build y hc
  let b := inv r
  have hb : col b = 0 := inv_zero hr
  have he : mul p.build (inv b) = y := by unfold b; rw [inv_twice]; exact her
  have hel := eligible_of_high ha hb hy he (plan_cost hp (col y)).1 hs
  have hl : target ≤ cap + p.first.length := by
    have h₁ : target ≤ estimate c a b + p.first.length := by
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hel).1
    exact h₁.trans (Nat.add_le_add_right (estimate_le ha b hb) _)
  exact hny (band_sound ha hp hq ht hb hmin hcol hy.1 he hel (bands _ hl htop))

theorem append_checks {us : List ℕ} (h : check q cap target radius split keys ts = true)
    (h' : check q cap target radius split keys us = true) :
    check q cap target radius split keys (ts ++ us) = true := by
  simp only [check, Bool.and_eq_true, List.all_append] at h h' ⊢
  exact ⟨h.1,h.2,h'.2⟩

theorem cover_of_check (ha : valid q (chart q) (generate q (chart q) cap) cap = true)
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (hc : check q cap target radius split keys ts = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts) :
    Covers 5 (q+1) target keys := by
  rw [check, Bool.and_eq_true] at hc
  exact cover_of_bands ha rfl hq ht hc.1 fun t hl hu =>
    List.all_eq_true.mp hc.2 t (range _ hl hu)

end UnitriangularModularDiameter.Exact.FoldedSix
