module

public import ExactDiameters.Six.Scans.PackedScan

/-! # Partitioning the compressed search by column cost and residue -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

open Sieve Direct

set_option maxHeartbeats 1500000

variable {q cap target radius split undo : ℕ} {a data : ByteArray} {c : Chart} {ps : Plans q}
    {b y : E q} {keys : List ℕ} {ts : List (ℕ × ℕ)} {parts : ℕ}

private theorem combine {α β : Type} {vs : List ℕ} {v : ℕ} (hv : v ∈ vs)
    (pick : ℕ → α) (test : α → Bool) (shrink : α → β) (f : β → Bool)
    (hx : (vs.map fun i => (test (pick i),shrink (pick i))).all Prod.fst = true)
    (hf : ((vs.map fun i => (test (pick i),shrink (pick i))).map Prod.snd).all f = true) :
    test (pick v) = true ∧ f (shrink (pick v)) = true := by
  have hi := List.mem_map_of_mem (f := fun i => (test (pick i),shrink (pick i))) hv
  exact ⟨List.all_eq_true.mp hx _ hi,
    List.all_eq_true.mp hf _ (List.mem_map_of_mem (f := Prod.snd) hi)⟩

theorem portion_sound (hdist : coversLabels a data = true) (hz : every (clears ps) (count q) = true) (ha : valid q c a cap = true) (hp : ps = plans q radius)
    (hq : q+1 ≤ 64) (ht : 0 < target) (hb : col b = 0)
    (hy : Minimal ps y) (hr : Reduced y)
    (hc : col (get ps (col y)).build = col y) (hn : normal q (col y) = col y) (hd : target ≤ len y)
    (he : mul (get ps (col y)).build (inv b) = y)
    (hel : eligible q c a target (get ps (col y)).first.length (block b) (row b) = true)
    (hu : permutes q undo = true)
    (htest : batch ps c data (directory q keys) (Vector.ofFn fun j => movesDown q j.val)
      target radius split ((get ps (col y)).first.length, parts) = true) :
    Named keys y := by
  let t := (get ps (col y)).first.length
  let rad := radii q radius
  have pos : 0 < parts := of_decide_eq_true (Bool.and_eq_true_iff.mp htest).1
  have hp' := every_spec (Bool.and_eq_true_iff.mp htest).2 _ (Nat.mod_lt (col y) pos)
  have hx : col y ∈ ((candidates ps t).filter fun v => v % parts == col y % parts) := by
    simp only [candidates,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨col_lt y,hn,rfl⟩,trivial⟩
  rw [portion, Bool.and_eq_true] at hp'
  let i := undo * block b % blocks q
  have hi : i < blocks q := Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos _))
  have hi' : permute q i = block b := eq_of_beq (every_spec hu _ (block_lt b))
  have hf := Slices.spec hp'.2 i (Nat.zero_le _) (by simpa using hi)
  rw [hi',inspect,possible_of_eligible hdist ha hb hel,Bool.not_true,Bool.false_or,
    Bool.or_eq_true] at hf
  rcases hf with h0|hf
  · have hj := selected_mem hdist (row_lt b) hel
    rw [List.isEmpty_iff.mp h0] at hj
    contradiction
  obtain ⟨hready,hs⟩ := combine hx (prepare ps rad) ready compile _ hp'.1 hf
  have hrw := sift_tested ha hp ht hd hdist (directory_keys q keys) hz (rad := rad) hq rfl hb hy hr hc he hel hs
  exact row_finish ha hp hq ht hb (rad := rad) rfl hy hd he hready hrw

theorem cover_of_bands (hdist : coversLabels a data = true)
    (ha : valid q c a cap = true) (hp : ps = plans q radius)
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (hv : every (good ps radius) (count q) = true) (hu : permutes q undo = true)
    (hz : every (clears ps) (count q) = true)
    (new : ts.all (batch ps c data (directory q keys) (Vector.ofFn fun j => movesDown q j.val)
      target radius split) = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → ∃ n, (t,n) ∈ ts) :
    Covers 5 (q+1) target keys := by
  intro g hg
  by_contra hn
  have hn' : ¬Named keys (pack g) := by simpa only [Named, decode_pack] using hn
  obtain ⟨y,hy,hny,hcol,hmin,hred⟩ := pick hv (b := pack g) (by rwa [decode_pack]) hn'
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
  apply hny
  obtain ⟨n,hn⟩ := range _ hl htop
  exact portion_sound hdist hz ha hp hq ht hb hmin hred hc hcol hy.1 he hel hu
    (List.all_eq_true.mp new _ hn)

theorem append_checks {us : List (ℕ × ℕ)}
    (h : check q cap target radius split undo keys ts = true)
    (h' : check q cap target radius split undo keys us = true) :
    check q cap target radius split undo keys (ts ++ us) = true := by
  simp only [check, verify, Bool.and_eq_true, List.all_append] at h h' ⊢
  exact ⟨h.1,h.2.1,h.2.2,h'.2.2⟩

theorem cover_of_check
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (hn : check q cap target radius split undo keys ts = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → ∃ n, (t,n) ∈ ts) :
    Covers 5 (q+1) target keys := by
  simp only [check, verify, Bool.and_eq_true] at hn
  exact cover_of_bands hn.1.2 hn.1.1 rfl hq ht hn.2.1.1.1 hn.2.1.1.2 hn.2.1.2 hn.2.2 range

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
