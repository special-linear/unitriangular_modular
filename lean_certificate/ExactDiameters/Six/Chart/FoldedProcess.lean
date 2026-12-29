module

public import ExactDiameters.Six.Chart.FoldedLeast
public import ExactDiameters.Six.Chart.FoldedRow

/-! # The masks preserve a least uncovered matrix -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

open Bits

variable {q cap target radius h r t : ℕ} {a rad : ByteArray} {c : Chart} {ps : Plans q}
    {b y : E q} {p : Lift q} {keys : List ℕ} {x : Choice q}

theorem mask_hit (hx : x = prepare ps rad (col y)) (hb : col b = 0)
    (hy : Minimal ps y) (he : mul (get ps (col y)).build (inv b) = y) :
    hit (atN x.mask (row b / 64)) (row b % 64) = true := by
  have hi : row b % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [hx]
  dsimp only [prepare]
  rw [atN_ofFn _ (chunk_lt (row_lt b)), packed _ _ _ _ hi, ite_eq_left hi]
  dsimp only
  rw [show 64*(row b / 64)+row b%64 = row b by omega]
  exact before_eq hb he hy.2.2

theorem gate_hit (hq : q+1 ≤ 64) (hx : x = prepare ps rad (col y)) (hb : col b = 0)
    (hy : Minimal ps y) (he : mul (get ps (col y)).build (inv b) = y) :
    atN x.z (row b) < 64 ∧ hit (fixBlock c x (block b)).allowed (atN x.z (row b)) = true := by
  let p := get ps (col y)
  let z := corner p (row b)
  have hz : z.val < 64 := lt_of_lt_of_le z.isLt hq
  have h₁ : atN x.z (row b) = z.val := by
    rw [hx]
    dsimp only [prepare]
    exact atN_ofFn _ (row_lt b)
  rw [h₁]
  refine ⟨hz,?_⟩
  have hu : tail p (block b) < width q := suffix_lt _
  have hx' : x.p = p := by rw [hx]; rfl
  dsimp only [fixBlock]
  rw [hx', hx]
  dsimp only [prepare]
  rw [atN_ofFn _ hu, packed _ _ _ _ hz, ite_eq_left z.isLt]
  dsimp only
  rw [zero_add, show head (q := q) z.val = z by
    apply Fin.ext; simp [head, Nat.mod_eq_of_lt z.isLt]]
  apply decide_eq_true
  rw [show pushDigit z (tail p (block b)) = col (inv y) from corner_tail hb he]
  exact hy.1

def rowInverses (q h : ℕ) :=
  Vector.ofFn (n := width q) fun r => inverseRow q h r.val

theorem forward_hit (hx : x = prepare ps rad (col y)) (hb : col b = 0)
    (hy : Minimal ps y) (he : mul (get ps (col y)).build (inv b) = y) :
    atN x.forward (plus q (adds q) (fixBlock c x (block b)).rotated
      (atN (rowInverses q (block b)) (row b))) = true := by
  rw [hx]
  dsimp only [fixBlock, prepare, rowInverses]
  rw [atN_ofFn _ (row_lt b), shift_eq hb, he, atN_ofFn _ (row_lt y)]
  exact after_eq hb he hy.2.1

theorem row_tested {xs : List (Choice q)}
    (ht : byBlock ps c a keys target t (adds q) xs h = true)
    (hr : r < width q) (he : eligible q c a target t h r = true)
    (hx : x ∈ xs) (hg : (fixBlock c x h).allowed ≠ 0)
    (hm : hit (atN x.mask (r/64)) (r%64) = true) :
    rowTest ps c a keys target t h (adds q) (rowInverses q h) x (fixBlock c x h) r = true := by
  let j := batch q c a target t h (r/64)
  have hb : hit j.bits (r%64) = true := batch_hit hr he
  have hj : j ∈ activeRows q c a target t h := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨r/64,List.mem_range.mpr (chunk_lt hr),rfl⟩,bne_iff_ne.mpr (ne_zero hb)⟩
  rw [byBlock, Bool.or_eq_true] at ht
  rcases ht with h0|ht
  · have := List.isEmpty_iff.mp h0
    rw [this] at hj
    contradiction
  have hp := List.all_eq_true.mp ht x hx
  dsimp only [process] at hp
  rw [Bool.or_eq_true, beq_iff_eq] at hp
  have hs := List.all_eq_true.mp (hp.resolve_left hg) _ hj
  have hj' : j.start / 64 = r/64 := by change 64*(r/64)/64 = _; omega
  have hf : hit (j.bits &&& atN x.mask (j.start/64)) (r%64) = true := by
    rw [inter,hj',hb,hm]; rfl
  rw [Bool.or_eq_true, beq_iff_eq] at hs
  have ht' := scan_sound (hs.resolve_left (ne_zero hf)) (by omega : r%64 < 64) hf
  rwa [show j.start + r%64 = r by change 64*(r/64)+r%64 = _; omega] at ht'

theorem row_finish (ha : valid q c a cap = true) (hp : ps = plans q radius)
    (hq : q+1 ≤ 64) (ht : 0 < target) (hb : col b = 0)
    (hx : x = prepare ps rad (col y)) (hy : Minimal ps y) (hd : target ≤ len y)
    (he : mul (get ps (col y)).build (inv b) = y) (hr : ready x = true)
    (hrw : rowTest ps c a keys target (get ps (col y)).first.length (block b)
      (adds q) (rowInverses q (block b)) x (fixBlock c x (block b)) (row b) = true) :
    Named keys y := by
  have hz := gate_hit (c := c) hq hx hb hy he
  have hf := forward_hit (c := c) hx hb hy he
  have hx' : x.p = get ps (col y) := by rw [hx]; rfl
  have h₁ : ∃ w, x.alt1 = alternative (get ps (col y)) w := by
    rw [hx]; exact ⟨_,rfl⟩
  have h₂ : ∃ w, x.alt2 = alternative (get ps (col y)) w := by
    rw [hx]; exact ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  rw [ready, Bool.and_eq_true, hx', hw, hv] at hr
  have hd' : target ≤ len (mul (get ps (col y)).build (inv b)) := by rwa [he]
  have nw := not_cheap ha hb hd' w hr.1
  have nv := not_cheap ha hb hd' v hr.2
  rw [rowTest, hf, Bool.not_true, Bool.or_false, Bool.or_eq_true, Bool.or_eq_true,
    Bool.or_eq_true, beq_iff_eq, hx', join_eta hb, he] at hrw
  rcases hrw with ((h|h)|h)|h
  · exact (singleton_ne_zero hz.1 hz.2 h).elim
  · dsimp only [fixBlock] at h
    rw [hw] at h
    exact (Bool.false_ne_true (nw.symm.trans h)).elim
  · dsimp only [fixBlock] at h
    rw [hv] at h
    exact (Bool.false_ne_true (nv.symm.trans h)).elim
  · exact exceptional_named (tryFull_sound ha hp ht hd h)

end UnitriangularModularDiameter.Exact.FoldedSix
