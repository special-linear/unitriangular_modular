module

public import ExactDiameters.Frames.Reduction.FrameGrid

/-! # Transferring a checked range of lengths to the next size -/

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
theorem transferred [BEq F] [LawfulBEq F] (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N)
    (hl : Compatible o z r) (hu : Agrees z u) (hs : stable z ps = true)
    (hp : ps = plans z radius) (hv : all (good z ps radius) (count (k+1) q) = true)
    (ha : Recognizes N target keys accept)
    (hsmall : small = plans o first) (hgood : all (good o small first) (count k q) = true)
    (hm : permutes k q undo = true) (hd : valid o c a base = true)
    (hx : Agrees o v)
    (bands : ts.all (sweep o small c a v.col
      (visit o small v passed) layers threshold) = true)
    (range : ∀ t, threshold ≤ base+t → t ≤ first → t ∈ ts)
    (ht : threshold ≤ target-t)
    (hpass : ∀ b, target-t ≤ M.len b → passed b = true →
      test o (testRow o z u r ps accept (index o z u ps t)) b = true) :
    Handled z N ps target keys t := by
  classical
  let f := fun b => decide (Covered N r ps target keys t b)
  have hand (a : E) (h : testRow o z u r ps accept (index o z u ps t) a = true) :
      ∀ i < signs k, f (o.flip i a) = true :=
    fun i hi => decide_eq_true (test_row M N hr hc hc' hl hu hs ha h i hi)
  have vis := visit_sound M (ps := small) (target := target-t) (f := f) (passed := passed) hx
    (fun b hb h => restore_of_test M hc hand (hpass b hb h))
  have cov := upper_tail M ht hd hsmall hgood hm hc hx.col vis bands range
  intro y hy hn hmin ht'
  obtain ⟨_,b,he,hb⟩ := split M N hr hp hv y
  have high : target ≤ N.len y := hy.1
  have good : Covered N r ps target keys t b := of_decide_eq_true (cov b (by omega))
  exact good y hy hn hmin ht' he

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
