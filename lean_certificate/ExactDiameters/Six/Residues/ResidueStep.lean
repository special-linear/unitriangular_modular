module

public import ExactDiameters.Six.Residues.ResidueSwitch

/-! # Reachability certified by the binary layers -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix.Chinese

set_option autoImplicit false

variable {c : Classes} {a : Layer c} {k i : ℕ} {t : T} {b : B}

def Sound (a : Layer c) (k : ℕ) :=
  ∀ i < c.reps.size, ∀ b : B, parity b = k%2 →
    (atN a i).testBit (indexB b) = true → len (pair (rep c i) b) ≤ k

theorem Sound.bound (ha : Sound a k) (hc : complete c = true)
    (hp : parity b = k%2) (h : (atN a (addr c t)).testBit (indexB b) = true) :
    len (pair t b) ≤ k := by
  obtain ⟨hi,s,hs,he⟩ := signed_slot hc t
  rw [← he,← flip_pair,len_flip s hs]
  exact ha _ hi b hp h

theorem start_sound (c : Classes) : Sound (start c) 0 := by
  intro i hi b hp h
  rw [start,atN_ofFn _ hi] at h
  split at h
  · rename_i ht
    have hz := zero_index b hp (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
    change rep c i == zero at ht
    rw [eq_of_beq ht,hz]
    change len (zero : M) ≤ 0
    exact (model 5).len_one.le
  · simp at h

theorem branch_sound (hc : complete c = true) (ha : Sound a k)
    (hp : parity b = (k+1)%2) {r : Color}
    (h : (branch a (Vector.ofFn (links c i)) r).testBit (indexB b) = true) :
    len (pair (rep c i) b) ≤ k+1 := by
  have take (s : Bool)
      (hm : (atN a (addr c (move (rep c i) (r,s)))).testBit (indexB (move b (r,s))) = true) :
      len (pair (rep c i) b) ≤ k+1 := by
    have he : parity (move b (r,s)) = k%2 := by rw [((valid_index b).2 r s).1,hp]; omega
    have hl := ha.bound hc he hm
    rw [← move_pair] at hl
    have ht : len (pair (rep c i) b) ≤ len (move (pair (rep c i) b) (r,s)) + 1 :=
      (model 5).move_back _ _
    omega
  simp only [branch,Vector.getElem_ofFn,links] at h
  have hh := pull_sound h false
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with hh|hh
  · exact take false hh
  · apply take true
    have he : indexB (move b (r,true)) = indexB (move b (r,false)) :=
      (((valid_index b).2 r true).2.symm.trans ((valid_index b).2 r false).2)
    rwa [he]

theorem step_sound (hc : complete c = true) (ha : Sound a k) :
    Sound (step (edges c) a) (k+1) := by
  intro i hi b hp h
  simp only [step,atN_ofFn _ hi,edges,Vector.getElem_ofFn,unite,Nat.testBit_or,
    Bool.or_eq_true] at h
  rcases h with (((h|h)|h)|h)|h <;> exact branch_sound hc ha hp h

theorem layer_sound (hc : complete c = true) (k : ℕ) : Sound (layer c (edges c) k) k := by
  induction k with
  | zero => exact start_sound _
  | succ k ih => exact step_sound hc ih

theorem closed_bound (hc : complete c = true) (ha : Sound a k) (h : closed a = true)
    (t : T) (b : B) (hp : parity b = k%2) : len (pair t b) ≤ k := by
  refine ha.bound hc hp ?_
  rw [eq_of_beq (every_spec h _ (signed_slot hc t).1)]
  exact full_bit (index_lt _)

/-- Filling one parity class also bounds the other class by one more move. -/
theorem ceiling (hc : complete c = true) (ha : Sound a k) (h : closed a = true)
    (g : M) : len g ≤ k+1 := by
  rw [← pair_projections g]
  by_cases hp : parity (binary g) = k%2
  · exact Nat.le_succ_of_le (closed_bound hc ha h _ _ hp)
  have he : parity (move (binary g) (0,false)) = k%2 := by
    rw [((valid_index (binary g)).2 0 false).1]
    have := parity_lt (binary g)
    omega
  have hl := closed_bound hc ha h (move (ternary g) (0,false)) _ he
  rw [← move_pair,pair_projections] at hl
  rw [pair_projections]
  have hu : len g ≤ len (move g (0,false)) + 1 := (model 5).move_back _ _
  omega

end UnitriangularModularDiameter.Exact.FoldedSix.Chinese
