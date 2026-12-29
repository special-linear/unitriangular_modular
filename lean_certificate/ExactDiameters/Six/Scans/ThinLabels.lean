module

public import SixThin
public import ExactDiameters.Common.SliceBounds

/-! # Soundness of the short and long distance ranges -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Packed.Thin

set_option autoImplicit false

variable {q cap n : Nat} {c : Chart} {z flags : ByteArray}

/-- The ordinary distance table represented by the two arrays. This
definition is used only to compare the two validity criteria. -/
def expand (z flags : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := z.size*2) fun i => (label z flags i.val + 1).toUInt8⟩

private theorem expand_size (z flags : ByteArray) :
    (expand z flags).size = z.size*2 := by
  unfold expand
  exact Array.size_ofFn

private theorem bounded (z flags : ByteArray) (i : Nat) : label z flags i ≤ 26 := by
  have hb : (z[i/2]!).toNat < 256 := UInt8.toNat_lt _
  simp only [label,upper]
  split
  · split
    · exact Nat.le_trans (Nat.min_le_left _ _) (by decide)
    split <;> omega
  · exact Nat.zero_le _

theorem read_label (z flags : ByteArray) (i : Nat) :
    dist (expand z flags) i = label z flags i := by
  have hs := expand_size z flags
  by_cases hi : i < z.size*2
  · rw [dist,getElem!_pos (expand z flags) i (show i < (expand z flags).size by omega),
      ByteArray.getElem_eq_getElem_data]
    have hb := bounded z flags i
    simp only [expand,Array.getElem_ofFn,Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  rw [dist,getElem!_neg (expand z flags) i (by omega),label,ite_eq_right hi]
  rfl

private theorem compact_get (hn : n ≤ z.size) (j : Nat) :
    (compactAt flags n z)[j]! = if j < n then clean flags j z[j]! else z[j]! := by
  induction n generalizing z with
  | zero => simp [compactAt]
  | succ n ih =>
    rw [compactAt,ih (by simp only [ByteArray.size_set!]; omega),
      ByteArray.getElem!_set! _ _ _ _ hn]
    by_cases h : n = j
    · subst j
      simp
    rw [ite_eq_right h]
    by_cases hj : j < n
    · rw [ite_eq_left hj,ite_eq_left (by omega : j < n+1)]
    rw [ite_eq_right hj,ite_eq_right (by omega : ¬ j < n+1)]

private theorem low_digit (flags : ByteArray) (i : Nat) (b : UInt8) :
    (clean flags i b).toNat % 16 = if small flags (2*i) then 0 else b.toNat % 16 := by
  have hb : b.toNat < 256 := UInt8.toNat_lt _
  simp only [clean,Nat.toUInt8,UInt8.toNat_ofNat']
  split <;> split <;> omega

private theorem high_digit (flags : ByteArray) (i : Nat) (b : UInt8) :
    (clean flags i b).toNat / 16 = if small flags (2*i+1) then 0 else b.toNat / 16 := by
  have hb : b.toNat < 256 := UInt8.toNat_lt _
  simp only [clean,Nat.toUInt8,UInt8.toNat_ofNat']
  split <;> split <;> omega

theorem clean_dominates (z flags : ByteArray) (i : Nat) (hi : i < z.size*2) :
    label z flags i ≤ upper (compactAt flags z.size z) i := by
  rw [label,ite_eq_left hi]
  by_cases h : small flags i = true
  · simp only [h,↓reduceIte,upper]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
  rw [ite_eq_right h]
  simp only [upper,beq_iff_eq,compact_get (Nat.le_refl z.size),
    ite_eq_left (by omega : i/2 < z.size)]
  by_cases he : i%2 = 0
  · rw [ite_eq_left he,ite_eq_left he,low_digit,show 2*(i/2) = i by omega,ite_eq_right h]
    exact Nat.le_refl _
  rw [ite_eq_right he,ite_eq_right he,high_digit,show 2*(i/2)+1 = i by omega,ite_eq_right h]
  exact Nat.le_refl _

theorem covers (z flags : ByteArray) :
    coversLabels (expand z flags) (compactAt flags z.size z) = true := by
  unfold coversLabels
  apply Slices.of_points
  intro i _ hi
  rw [expand_size] at hi
  apply decide_eq_true
  rw [read_label]
  exact clean_dominates z flags i (by omega)

private theorem every_iff (p : Nat → Bool) (n : Nat) :
    every p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,hh⟩ i hi
      by_cases he : i = n
      · exact he.symm ▸ h
      · exact hh _ (by omega)
    exact fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩

private theorem split_range {p : Nat → Bool} {s n d : Nat}
    (h : ∀ i, s ≤ i → i < s+n → p i = true) : parallel p s n d = true := by
  induction d generalizing s n with
  | zero =>
    rw [parallel,every_iff]
    exact fun i hi => h (s+i) (by omega) (by omega)
  | succ d ih =>
    rw [parallel,Bool.and_eq_true]
    exact ⟨ih (fun i hi hu => h i (by omega) (by omega)),
      ih (fun i hi hu => h i hi (by omega))⟩

theorem valid_table (h : validated q c z flags cap = true) :
    valid q c (expand z flags) cap = true := by
  obtain ⟨hc,hm⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hc,split_range ?_⟩
  intro i _ hi
  have hp := (every_iff _ _).mp hm i (by omega)
  apply (every_iff _ _).mpr
  intro j hj
  have he := (every_iff _ _).mp hp j hj
  simp only [descends,down,estimate,read_label]
  exact he

end UnitriangularModularDiameter.Exact.FoldedSix.Packed.Thin
