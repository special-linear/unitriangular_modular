module

public import ExactDiameters.Frames.Reduction.FrameHunt

/-! # A common high-distance search for several column costs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {threshold base first last layers undo : ℕ} {a : ByteArray} {c : Chart}
    {small : Plans k q E} {sel : Visit k E} {ts : List ℕ}
    {v : Arithmetic E} {d : Solver E} {tests : List (ℕ × (E → Bool))}

def Handled (z : Ops (k+1) q F) (N : Model z) (ps : Plans (k+1) q F)
    (target : ℕ) (keys : List ℕ) (t : ℕ) :=
  ∀ y, High target (N.decode y) → z.normal (z.col y) = z.col y → Minimal z ps y →
    (get ps (z.col y)).word.length = t → N.Named keys y

theorem cover_of_bands (hr : Fits M N r)
    (hp : ps = plans z radius) (hv : all (good z ps radius) (count (k+1) q) = true)
    (hm : Ceiling M cap)
    (cover : ∀ t, target ≤ t + cap → t ≤ radius → Handled z N ps target keys t) :
    Covers (k+2) (q+1) target keys := by
  intro g hg
  by_contra hn
  have hn' : ¬N.Named keys (N.pack g) := by
    change ¬∃ j ∈ keys, Represents (N.decode (N.pack g)) (ofKey (k+2) (q+1) j)
    rwa [N.restore]
  obtain ⟨y,hy,hny,hnorm,hmin⟩ :=
    N.least_uncovered hv (b := N.pack g) (by rwa [N.restore]) hn'
  obtain ⟨ht,b,_,hb⟩ := split M N hr hp hv y
  have hl : target ≤ (get ps (z.col y)).word.length + cap :=
    hy.1.trans (hb.trans (Nat.add_le_add_left (hm b) _))
  exact hny (cover _ hl ht y hy hnorm hmin rfl)

theorem handle_of_residual (hr : Fits M N r) (hu : Agrees z u)
    (hp : ps = plans z radius) (hv : all (good z ps radius) (count (k+1) q) = true)
    (ha : Recognizes N target keys accept)
    (hf : ∀ b, target-t ≤ M.len b →
      residual z u r ps (directory z ps t) accept b = true) :
    Handled z N ps target keys t := by
  intro y hy hn hmin ht
  obtain ⟨_,b,he,hb⟩ := split M N hr hp hv y
  have hl : target ≤ N.len y := hy.1
  apply ha y hy
  exact residual_sound M N hr hu he hmin hn ht (hf b (by omega))

theorem lifted {f : E → Bool}
    (hs : AllSigns M) (hu : Agrees o v)
    (ha : valid o c a base = true) (hp : small = plans o first)
    (hv : all (good o small first) (count k q) = true) (hm : permutes k q undo = true)
    (hd : Bound M d)
    (bands : ts.all (sweep o small c a v.col
      (visit o small v (cascade o d tests)) layers threshold) = true)
    (range : ∀ t, threshold ≤ base+t → t ≤ first → t ∈ ts)
    (ht : threshold ≤ t) (hx : (t,f) ∈ tests) :
    ∀ b, t ≤ M.len b → f b = true :=
  upper_tail M ht ha hp hv hm hs hu.col
    (visit_sound M hu fun _ hy => cascade_sound M hd hx hy) bands range

end UnitriangularModularDiameter.Exact.Frames.Relay
