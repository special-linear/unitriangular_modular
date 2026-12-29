module

public import FrameRelay
public import ExactDiameters.Frames.Models.FrameMinimal

/-! # Restoring every orientation after choosing a minimal column -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q target radius : ℕ} {E : Type} {o : Ops k q E} {ps : Plans k q E}
    {b : E} {f : E → Bool} (M : Model o)

def AllSigns := ∀ s, ∃ i < signs k, M.colors i = s

def Seen (f : E → Bool) (b : E) :=
  ∃ x, restore o f x = true ∧ Represents (M.decode b) (M.decode x)

theorem seen_self (h : restore o f b = true) : Seen M f b := by
  refine ⟨b,h,M.decode b,1,Or.inl rfl,?_⟩
  have he : signDiagonal (q+1) (1 : Fin (k+1) → ℤˣ) = 1 := by
    simp [signDiagonal,Matrix.diagonal_one]
  rw [he,one_mul,mul_one]

theorem seen_mirror (h : Seen M f (o.mirror b)) : Seen M f b := by
  obtain ⟨x,hx,hr⟩ := h
  exact ⟨x,hx,hr.of_reflect (M.reflection b)⟩

theorem seen_inv (h : Seen M f (o.inv b)) : Seen M f b := by
  obtain ⟨x,hx,hr⟩ := h
  rw [M.inverse] at hr
  exact ⟨x,hx,hr.of_inv⟩

theorem seen_flip {i : ℕ} (hi : i < signs k) (h : Seen M f (o.flip i b)) :
    Seen M f b := by
  obtain ⟨x,hx,hr⟩ := h
  exact ⟨x,hx,hr.of_signs _ (M.conjugate i hi b)⟩

theorem seen_sound (hc : AllSigns M) (h : Seen M f b) : f b = true := by
  obtain ⟨x,hx,y,s,ho,he⟩ := h
  obtain ⟨i,hi,rfl⟩ := hc s
  have hb : M.decode (o.flip i x) = y := by
    apply matrix_injective
    rw [M.conjugate i hi]
    exact (undo_signs _ he).symm
  have ht := List.all_eq_true.mp hx i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at ht
  have inj := Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  rcases ho with h|h|h|h
  · have := inj (hb.trans h)
    exact this ▸ ht.1.1
  · have hu : o.inv (o.flip i x) = b := inj (by rw [M.inverse,hb,h,inv_inv])
    exact hu ▸ ht.2.1
  · have hu : o.mirror (o.flip i x) = b := by
      apply inj
      apply matrix_injective
      rw [M.reflection,hb,h,reflect_reflect]
    exact hu ▸ ht.1.2
  · have hu : o.mirror (o.inv (o.flip i x)) = b := by
      apply inj
      apply matrix_injective
      rw [M.reflection,M.inverse,hb,reflected_inverse h,inv_inv,reflect_reflect]
    exact hu ▸ ht.2.2

theorem least (hv : all (good o ps radius) (count k q) = true)
    (hb : target ≤ M.len b) (hn : ¬Seen M f b) :
    ∃ y : E, target ≤ M.len y ∧ ¬Seen M f y ∧
      o.normal (o.col y) = o.col y ∧ Minimal o ps y := by
  classical
  let score (x : E) := (get ps (o.col x)).score
  have ex : ∃ t, ∃ x, M.len x = M.len b ∧ ¬Seen M f x ∧ score x = t :=
    ⟨_,b,rfl,hn,rfl⟩
  obtain ⟨x,hx,hxn,hp⟩ := Nat.find_spec ex
  obtain ⟨_,_,hs,hu,s,hs',he⟩ := good_spec (all_spec hv _ (M.col_lt x))
  have he' : o.col (o.flip s x) = o.normal (o.col x) := (M.flip_col s x).symm.trans he
  let y := o.flip s x
  have hy : M.len y = M.len b := (M.len_flip s hs' x).trans hx
  have hyn : ¬Seen M f y := fun h => hxn (seen_flip M hs' h)
  have hy' : score y = Nat.find ex := by
    unfold score y; rw [he', ← hs]; exact hp
  have best (z : E) (h : M.len z = M.len y) (hnz : ¬Seen M f z) :
      score y ≤ score z := by
    rw [hy']
    exact Nat.find_min' ex ⟨z,h.trans hy,hnz,rfl⟩
  refine ⟨y,?_,hyn,?_,?_,?_,?_⟩
  · rwa [hy]
  · unfold y; rw [he', hu]
  · exact best _ (M.len_inv y) (fun h => hyn (seen_inv M h))
  · exact best _ (M.len_mirror y) (fun h => hyn (seen_mirror M h))
  · exact best _ ((M.len_mirror _).trans (M.len_inv y))
      (fun h => hyn (seen_inv M (seen_mirror M h)))

end UnitriangularModularDiameter.Exact.Frames.Relay
