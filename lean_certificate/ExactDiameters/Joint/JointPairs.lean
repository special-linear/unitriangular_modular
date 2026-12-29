module

public import ExactDiameters.Joint.JointStrip
public import ExactDiameters.Joint.JointIndex

/-! # Restoring every compatible pair of sparse boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {k q t cap target n i j : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic E} {r : Coordinates E F}
    {w : Center.Interior E F} {b : E} {y : F} {h : Search}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z) {c : Chart} {a : ByteArray}

structure Four (z : Ops (k+1) q F) (ps : Plans (k+1) q F) (t : ℕ) (y : F) : Prop where
  forward : high ps t (z.col y) = true
  dual : high ps t (z.col (z.mirror (z.inv y))) = true
  backward : high ps t (z.col (z.inv y)) = true
  face : high ps t (z.col (z.mirror y)) = true

include N in
theorem in_vectors (hy : Four z ps t y) :
    (point z y).v ∈ vectors ps t ∧ (point z y).s ∈ vectors ps t :=
  ⟨vector_mem (N.col_lt _) hy.forward, vector_mem (N.col_lt _) hy.dual⟩

include N in
theorem opposite (hy : Four z ps t y) : Four z ps t (z.inv y) :=
  ⟨hy.backward,by rw [N.inv_twice]; exact hy.face,
    by rw [N.inv_twice]; exact hy.forward,hy.dual⟩

variable [BEq E] [BEq F] [LawfulBEq F]

theorem compare_sound (hw : Center.Lawful M N w) (hr : Laws o z w r)
    (hu : Agrees o u) (hd : valid o c a cap = true) (hf : Recognizes N target keys accept)
    (hy : High target (N.decode y)) (hv : Four z ps t y)
    (hs : let l := vectors ps t
          let d := catalog o z w r ps t h n
          let p := point z y
          let p' := point z (z.inv y)
          compareAt z w u r c a target accept d (w.core y) (o.inv (w.core y))
            (both l p.v p'.v) (both l p.s p'.s) p.a = true) :
    N.Named keys y := by
  obtain ⟨h₁,h₂⟩ := in_vectors N hv
  have hop := opposite N hv
  obtain ⟨h₃,h₄⟩ := in_vectors N hop
  have ha (x : F) : (point z x).a < q+1 := Nat.mod_lt _ (Nat.succ_pos _)
  dsimp only [compareAt,catalog,both] at hs
  rw [data_idx (p := point z y) _ h₁ h₂ (ha _), entry_of_high hr hv.forward hv.dual,
    keys_idx _ h₁,keys_idx _ h₂] at hs
  dsimp only [Bool.not_true,Bool.false_or] at hs
  rw [data_idx (p := point z (z.inv y)) _ h₃ h₄ (ha _),entry_of_high hr hop.forward hop.dual] at hs
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,← hr.inverse] at hs
  have h₅ : target ≤ N.len y := hy.1
  have h₆ : target ≤ N.len (z.inv y) := by rwa [N.len_inv]
  rcases hs with h|h
  · split at h <;> rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (h₅.not_gt (drops_sound M N hw hr hu hd h)).elim
    · exact (h₆.not_gt (drops_sound M N hw hr hu hd h)).elim
    · exact (h₆.not_gt (drops_sound M N hw hr hu hd h)).elim
    · exact (h₅.not_gt (drops_sound M N hw hr hu hd h)).elim
  exact hf _ hy (by rwa [hr.decompose] at h)

theorem pairs_sound (hw : Center.Lawful M N w) (hr : Laws o z w r)
    (hu : Agrees o u) (hd : valid o c a cap = true) (hf : Recognizes N target keys accept)
    (hy : High target (N.decode y)) (hv : Four z ps t y)
    (hp : prefer o r (point z y).v = true) (ha : (point z y).a ≤ (q+1)/2)
    (hs : let l := vectors ps t
          let d := catalog o z w r ps t h n
          pairs z w u r c a target accept d (probes r (l.filter (prefer o r))) (probes r l)
            (w.core y) (o.inv (w.core y)) = true) : N.Named keys y := by
  obtain ⟨h₁,h₂⟩ := in_vectors N hv
  obtain ⟨h₃,h₄⟩ := in_vectors N (opposite N hv)
  let f := entry o z w r ps t h n
  have hx := image_mem (u := u) (r := r) (b := o.inv (w.core y)) f h₁ h₃
    (List.mem_filter.mpr ⟨h₁,hp⟩) (by rw [hu.col,hr.column])
  have hy' := image_mem (u := u) (r := r) (b := r.reflect (w.core y)) f h₂ h₄ h₂
    (by rw [hu.col,hr.row])
  dsimp only [pairs,catalog] at hs
  exact compare_sound M N hw hr hu hd hf hy hv
    (all_spec (List.all_eq_true.mp (List.all_eq_true.mp hs _ hx) _ hy') _ (Nat.lt_succ_of_le ha))

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
