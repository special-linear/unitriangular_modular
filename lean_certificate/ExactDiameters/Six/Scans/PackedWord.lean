module

public import SixPacked
public import ExactDiameters.Six.Scans.DirectCover

/-! # Soundness of the compressed upper estimates and orbit lookup -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed

set_option autoImplicit false

open Direct

variable {q t target budget : ℕ} {a z : ByteArray} {c : Chart} {ps : Plans q}
    {g : E q} {keys : List ℕ} {ks : Directory}

theorem dist_le (hz : coversLabels a z = true) (i : ℕ) : dist a i ≤ upper z i := by
  by_cases hi : i < a.size
  · exact of_decide_eq_true (Slices.spec hz i (Nat.zero_le _) (by simpa using hi))
  rw [dist, getElem!_neg a i hi]
  exact Nat.zero_le _

theorem listed_sound (he : ks.keys = keys.toArray) (h : listed ks g = true) :
    exceptional keys g = true := by
  obtain ⟨u,_,h⟩ := List.any_eq_true.mp h
  split at h
  · rename_i hi
    have hu := Bool.and_eq_true_iff.mp h
    have hm : ks.keys[u.1] ∈ keys := by
      have hh := Array.getElem_mem (xs := ks.keys) hi
      rw [← List.mem_toArray, ← he]
      exact hh
    refine List.any_eq_true.mpr ⟨_,hm,List.any_eq_true.mpr ⟨u.2,?_,hu.2⟩⟩
    exact List.mem_range.mpr (of_decide_eq_true hu.1)
  · contradiction

theorem directory_keys (q : ℕ) (keys : List ℕ) : (directory q keys).keys = keys.toArray := by
  rfl

theorem fast_sound (hz : coversLabels a z = true) (h : fast ps c z budget g = true) :
    Direct.fast ps c a budget g = true := by
  simp only [fast, Direct.fast, price, Direct.price, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (decide_eq_true ((Nat.add_le_add_right (dist_le hz _) _).trans (of_decide_eq_true h)))
  · exact Or.inr (decide_eq_true ((Nat.add_le_add_right (dist_le hz _) _).trans (of_decide_eq_true h)))

theorem quick_sound (hz : coversLabels a z = true) (h : quick ps c z budget g = true) :
    Direct.quick ps c a budget g = true := by
  simp only [quick, Direct.quick, Bool.or_eq_true] at h ⊢
  exact h.imp (fun e => e.imp (fast_sound hz) (fun u =>
    u.imp (fast_sound hz) (fast_sound hz))) (fast_sound hz)

theorem reduce_sound (hz : coversLabels a z = true) (hv : every (clears ps) (count q) = true)
    (h : reduce ps c z budget g t = true) : solves ps c a g budget t = true := by
  induction t generalizing g budget with
  | zero =>
    rw [solves, ← quick_eq hv]
    exact quick_sound hz h
  | succ t ih =>
    rw [reduce,Bool.or_eq_true,Bool.and_eq_true,Bool.or_eq_true] at h
    rw [solves,← quick_eq hv,Bool.or_eq_true,Bool.and_eq_true,Bool.or_eq_true]
    rcases h with h|⟨hb,h|h⟩
    · exact Or.inl (quick_sound hz h)
    · obtain ⟨i,hi,h⟩ := List.any_eq_true.mp h
      exact Or.inr ⟨hb,Or.inl (List.any_eq_true.mpr ⟨i,hi,ih h⟩)⟩
    · obtain ⟨i,hi,h⟩ := List.any_eq_true.mp h
      exact Or.inr ⟨hb,Or.inr (List.any_eq_true.mpr ⟨i,hi,ih h⟩)⟩

theorem finish_sound {cap radius : ℕ} (hz : coversLabels a z = true)
    (hv : every (clears ps) (count q) = true) (he : ks.keys = keys.toArray)
    (ha : valid q c a cap = true) (hp : ps = plans q radius) (ht : 0 < target)
    (hd : target ≤ len g) (h : finish ps c z ks target g = true) :
    tryFull ps c a keys target g = true := by
  have short {d : ℕ} {b : E q} (hs : reduce ps c z (target-1) b d = true) :
      len b ≤ target-1 :=
    (search ha hp).solves_sound (budget := target-1) (b := b) (depth := d)
      (reduce_sound hz hv hs)
  have no {d : ℕ} (hs : reduce ps c z (target-1) g d = true) : False := by
    have := short hs
    omega
  have signs {d : ℕ} (hs : signedTest ps c z (target-1) d g = true) : False := by
    obtain ⟨i,hi,hx⟩ := List.any_eq_true.mp hs
    have hh := short hx
    rw [len_flip i (List.mem_range.mp hi)] at hh
    omega
  simp only [finish, Bool.or_eq_true] at h
  rcases h with (((((h|h)|h)|h)|h)|h)|h
  · exact (no h).elim
  · simp only [tryFull, Bool.or_eq_true]
    exact Or.inl (Or.inl (Or.inr (listed_sound he h)))
  · exact (no h).elim
  · exact (no h).elim
  · exact (signs h).elim
  · exact (signs h).elim
  · exact (no h).elim

theorem cheap_sound (hz : coversLabels a z = true) {x : Alternate q}
    {b : Address} {bound r : ℕ} (h : cheap c z x b bound r = true) :
    FoldedSix.cheap c a x b bound r = true :=
  decide_eq_true ((dist_le hz _).trans_lt (of_decide_eq_true h))

end UnitriangularModularDiameter.Exact.FoldedSix.Packed
