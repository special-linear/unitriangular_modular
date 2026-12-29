module

public import ExactDiameters.Six.Scans.PackedActive

/-! # Soundness of the row scans with compressed distances -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

open Bits Sieve Direct

variable {q i : ℕ}

variable {ps : Plans q} {c : Chart} {a data : ByteArray} {keys : List Nat} {ks : Directory}
    {target t : Nat} {back : E q} {add : Adds} {rows : Vector Nat (width q)}
    {x : Selectors q} {b : FixedBlock q} {start n : Nat} {z : Mask}

theorem walk_sound (hs : walk ps c data ks target t add rows back x b start n z = true)
    (hi : i < 64) (hz : hit z i = true) :
    rowOK ps c data ks target t add rows back x b (start+i) = true := by
  have hn := ne_zero hz
  induction n generalizing z with
  | zero =>
    rw [walk, beq_iff_eq] at hs
    exact (hn hs).elim
  | succ n ih =>
    simp only [walk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
    rcases hs with h0|⟨ht,hs⟩
    · exact (hn h0).elim
    by_cases he : select z = i
    · rw [← he]; exact ht
    have hv := keep hi (select_lt z) hz he
    exact ih hs hv (ne_zero hv)


variable {u : Choice q} {y v : E q} {rad : ByteArray}

theorem sift_tested {cap radius : ℕ} (ha : valid q c a cap = true)
    (hps : ps = plans q radius) (ht : 0 < target) (hd : target ≤ len y)
    (hhz : coversLabels a data = true) (hk : ks.keys = keys.toArray)
    (hcps : every (clears ps) (count q) = true) (hq : q+1 ≤ 64) (hx : u = prepare ps rad (col y)) (hb : col v = 0)
    (hy : Minimal ps y) (hr : Reduced y) (hp : col (get ps (col y)).build = col y)
    (he : mul (get ps (col y)).build (inv v) = y)
    (hel : eligible q c a target t (block v) (row v) = true)
    (hc : sift ps c data ks target t (adds q) (rowInverses q (block v))
      (active q c data target t (block v)) (join q (block v) 0) (inv (join q (block v) 0))
      (Vector.ofFn fun j => movesDown q j.val) (compile u) = true) :
    rowTest ps c a keys target t (block v) (adds q) (rowInverses q (block v)) u
      (fixBlock c u (block v)) (row v) = true := by
  have hg := cached_hit hq hx hb hy hr hp he
  have hh : u.p = get ps (col y) := by rw [hx]; rfl
  simp only [sift, compile, lastOf_eq, coreOf_eq, rowOf_eq] at hc
  rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq,bne_iff_ne] at hc
  rcases hc with (h|h)|hc
  · exact (hg.1 h).elim
  · rw [hh, core_eq he, atN_ofFn _ (block_lt (inv y))] at h
    exact (h (reduced_mask hr hp)).elim
  let j := selected q c data target t (block v) (row v)
  have hs := List.all_eq_true.mp hc j (selected_mem hhz (row_lt v) hel)
  have hj : j.start / 64 = row v / 64 := by change 64*(row v/64)/64 = _; omega
  have hz : hit (j.bits &&& atN
      (atN (cache u) (last (join q (block v) 0) (inv u.p.build))).rows (j.start/64))
      (row v%64) = true := by
    rw [inter,hj, hg.2, Bool.and_true]
    exact selected_hit hhz (row_lt v) hel
  rw [Bool.or_eq_true, beq_iff_eq] at hs
  have hh' := walk_sound (hs.resolve_left (ne_zero hz)) (by omega : row v%64 < 64) hz
  rw [show j.start + row v%64 = row v by change 64*(row v/64)+row v%64 = _; omega] at hh'
  simp only [rowTest, rowOK, Bool.or_eq_true] at hh' ⊢
  rcases hh' with h|((h|h)|h)
  · exact Or.inl (Or.inl (Or.inr (cheap_sound hhz h)))
  · rw [sumRow_eq] at h
    exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inr (cheap_sound hhz h))
  · right
    rw [rowInverses, atN_ofFn _ (row_lt v), assemble_eq u.p hb, hh, he] at h
    rw [join_eta hb,hh,he]
    exact finish_sound hhz hcps hk ha hps ht hd h

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
