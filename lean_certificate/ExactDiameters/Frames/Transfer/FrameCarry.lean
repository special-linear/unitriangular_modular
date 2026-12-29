module

public import ExactDiameters.Frames.Transfer.FrameTransfer
public import ExactDiameters.Frames.Transfer.FrameOrder

/-! # Transferring a range with sign reduction and a length condition -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {threshold base first layers undo : ℕ} {a : ByteArray} {c : Chart}
    {small : Plans k q E} {sel : Visit k E} {ts : List ℕ}
    {v : Arithmetic E} {passed : E → Bool}

/-- Every oriented residual reaching the specified threshold goes through
the same search. Its length determines which outer tests are needed. -/
theorem ranked_transfer [BEq F] [LawfulBEq F] (P : ℕ → Prop) (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N)
    (hl : Compatible o z r) (hu : Agrees z u) (hs : stable z ps = true)
    (hp : ps = plans z radius) (hv : all (good z ps radius) (count (k+1) q) = true)
    (ha : Recognizes N target keys accept)
    (hsmall : small = plans o first) (hgood : all (good o small first) (count k q) = true)
    (hm : permutes k q undo = true) (hd : valid o c a base = true)
    (hx : Agrees o v)
    (bands : ts.all (sweep o small c a v.col
      (visit o small v (reduced o (ranking o) passed)) layers threshold) = true)
    (range : ∀ t, threshold ≤ base+t → t ≤ first → t ∈ ts)
    (ht : threshold ≤ target-t)
    (necessary : ∀ y b, High target (N.decode y) →
      (get ps (z.col y)).word.length = t →
      z.mul (get ps (z.col y)).build (z.inv (r.embed b)) = y → P (M.len b))
    (hpass : ∀ b, target-t ≤ M.len b → P (M.len b) → passed b = true →
      test o (testRow o z u r ps accept (index o z u ps t)) b = true) :
    Handled z N ps target keys t := by
  classical
  let f := fun b => decide (Covered N r ps target keys t b)
  have hand (a : E) (h : testRow o z u r ps accept (index o z u ps t) a = true) :
      ∀ i < signs k, f (o.flip i a) = true :=
    fun i hi => decide_eq_true (test_row M N hr hc hc' hl hu hs ha h i hi)
  have cov : ∀ b, target-t ≤ M.len b → f b = true := by
    refine ranked_tail M ht hd hsmall hgood hm hc hx.col ?_ bands range
    intro w b hb hmin hy he hskip h
    simp only [visit,delta_product M hx hb,he,Bool.or_eq_true,decide_eq_true_eq,reduced,
      hskip,Bool.false_or] at h
    by_cases cond : P (M.len w)
    · apply restore_of_test M hc hand
      exact hpass w hy cond (h.resolve_left hmin.2.1.not_gt)
    have impossible (x : E) (he : M.len x = M.len w) : f x = true := by
      apply decide_eq_true
      intro y h _ _ ht he'
      exact (cond (he ▸ necessary y x h ht he')).elim
    apply List.all_eq_true.mpr
    intro i hi
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true]
    exact ⟨⟨impossible _ (M.len_flip i hi _),
      impossible _ ((M.len_mirror _).trans (M.len_flip i hi _))⟩,
      impossible _ ((M.len_inv _).trans (M.len_flip i hi _)),
      impossible _ ((M.len_mirror _).trans ((M.len_inv _).trans (M.len_flip i hi _)))⟩
  intro y hy hn hmin ht'
  obtain ⟨_,b,he,hb⟩ := split M N hr hp hv y
  have high : target ≤ N.len y := hy.1
  have good : Covered N r ps target keys t b := of_decide_eq_true (cov b (by omega))
  exact good y hy hn hmin ht' he

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
