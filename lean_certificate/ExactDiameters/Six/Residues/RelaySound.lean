module

public import ExactDiameters.Six.Residues.RelayRestore

/-! # Applying the next test to the entire upper tail in size six -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Relay

set_option autoImplicit false

open Sieve Direct

set_option maxHeartbeats 1300000

variable {q t start n target cap split radius undo : ℕ} {a : ByteArray} {c : Chart}
    {ps : Plans q} {f testNext : E q → Bool} {ts : List ℕ}
    {add : Adds} {rows : Vector ℕ (width q)} {js : List Chunk}
    {middle back : E q} {x : Selectors q} {b : FixedBlock q} {z : Mask}
    {down : Vector Mask (blocks q)}

private theorem row_sound (h : rowOK ps c a f target t add rows back x b start = true) :
    Direct.rowOK ps c a (accepted f) target t add rows back x b start = true := by
  simp only [rowOK,Direct.rowOK,finish,Direct.finish,Bool.or_eq_true] at h ⊢
  apply h.imp id
  intro u
  apply u.imp id
  intro v
  rcases v with v|v
  · exact Or.inl (Or.inl (Or.inl (Or.inl v)))
  · exact Or.inl (Or.inl (Or.inr (accepted_key v)))

private theorem walk_sound (h : walk ps c a f target t add rows back x b start n z = true) :
    Direct.walk ps c a (accepted f) target t add rows back x b start n z = true := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    simp only [walk, Direct.walk, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp id (fun e => ⟨row_sound e.1, ih e.2⟩)

private theorem sift_sound (h : sift ps c a f target t add rows js middle back down x = true) :
    Direct.sift ps c a (accepted f) target t add rows js middle back down x = true := by
  simp only [sift, Direct.sift, Bool.or_eq_true, List.all_eq_true] at h ⊢
  exact h.imp id (fun h j hj => (h j hj).imp id walk_sound)

private theorem inspect_sound {xs : List (Selectors q)} {ok : Vector Bool c.reps.size}
    {i : ℕ} (h : inspect ps c a f target t add xs ok down i = true) :
    Direct.inspect ps c a (accepted f) target t add xs ok down i = true := by
  simp only [inspect,Direct.inspect, Bool.or_eq_true, List.all_eq_true] at h ⊢
  exact h.imp id (fun e => e.imp id (fun h x hx => sift_sound (h x hx)))

private theorem serial_mono {p r : ℕ → Bool} (hr : ∀ i, p i = true → r i = true)
    (h : Slices.serial p start n = true) : Slices.serial r start n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Slices.serial, Bool.and_eq_true] at h ⊢
    exact ⟨hr _ h.1,ih h.2⟩

private theorem all_mono {p r : ℕ → Bool} (hr : ∀ i, p i = true → r i = true)
    (h : Slices.all p start n split = true) : Slices.all r start n split = true := by
  induction split generalizing start n with
  | zero => exact serial_mono hr h
  | succ split ih =>
    rw [Slices.all,Slices.both,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,ih h.2⟩

private theorem portion_sound (h : portion ps c a f down target radius split t = true) :
    Direct.portion ps c a (accepted f) down target radius split t = true := by
  rw [portion, Bool.and_eq_true] at h
  rw [Direct.portion, Bool.and_eq_true]
  exact ⟨h.1,all_mono (fun _ => inspect_sound) h.2⟩

theorem upper_tail (ha : valid q c a cap = true) (hp : ps = plans q radius)
    (hq : q+1 ≤ 64) (ht : 0 < target)
    (hv : every (good ps radius) (count q) = true) (hu : permutes q undo = true)
    (hz : every (clears ps) (count q) = true)
    (h : passed ps c a target radius split f ts = true)
    (range : ∀ t, target ≤ cap+t → t ≤ radius → t ∈ ts)
    (cont : ∀ g, target ≤ len g → f g = true → restore testNext g = true)
    (g : E q) (hg : High target (decode g)) : testNext g = true := by
  have hc : Covers 5 (q+1) target (accepted f) := by
    refine Direct.cover_of_bands ha hp hq ht hv hu hz (split := split) ?_ range
    exact List.all_eq_true.mpr (fun _ hmem => portion_sound (List.all_eq_true.mp h _ hmem))
  obtain ⟨k,hk,hr⟩ := hc _ hg
  obtain ⟨hk,hf⟩ := List.mem_filter.mp hk
  apply restore_sound
  refine ⟨k,List.mem_filter.mpr ⟨hk,cont (read q k) ?_ hf⟩,hr⟩
  rw [len, read_key, decode_pack, hr.length_eq]
  exact hg.1

end UnitriangularModularDiameter.Exact.FoldedSix.Relay
