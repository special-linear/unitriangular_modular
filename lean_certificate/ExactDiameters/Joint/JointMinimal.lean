module

public import ExactDiameters.Frames.Reduction.FrameLifted
public import JointProduct

/-! # Passing from short columns to four simultaneous inequalities -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {k q t cap target n i j : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic E} {r : Coordinates E F}
    {w : Center.Interior E F} {b : E} {y : F} {h : Search}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z) {c : Chart} {a : ByteArray} {radius : ℕ} {l : Link E F}

def Miss (target : ℕ) (keys : List ℕ) (x : F) :=
  High target (N.decode x) ∧ ¬N.Named keys x

theorem miss_of_length {x : F} (hy : Miss N target keys y) (he : N.len x = N.len y)
    (hn : N.Named keys x → N.Named keys y) : Miss N target keys x := by
  refine ⟨?_,fun h => hy.2 (hn h)⟩
  unfold Model.len at he
  rw [High,he]
  exact hy.1

theorem miss_flip (hy : Miss N target keys y) (hi : i < signs (k+1)) :
    Miss N target keys (z.flip i y) :=
  miss_of_length N hy (N.len_flip i hi _) (fun h => N.named_flip hi h)

theorem miss_inv (hy : Miss N target keys y) : Miss N target keys (z.inv y) :=
  miss_of_length N hy (N.len_inv y) (fun h => N.named_inv h)

theorem miss_reflect (hy : Miss N target keys y) : Miss N target keys (z.mirror y) :=
  miss_of_length N hy (N.len_mirror y) (fun h => N.named_mirror h)

include N in
theorem length_of_score (hp : ps = plans z radius)
    (hv : all (good z ps radius) (count (k+1) q) = true) (x y : F)
    (h : (get ps (z.col x)).score ≤ (get ps (z.col y)).score) :
    (get ps (z.col x)).word.length ≤ (get ps (z.col y)).word.length := by
  have eq (b : F) : (get ps (z.col b)).score =
      (get ps (z.col b)).word.length * count (k+1) q + z.normal (z.col b) := by
    simp only [hp,get,plans,Vector.getElem_ofFn,plan,Nat.mod_eq_of_lt (N.col_lt b)]
  obtain ⟨_,_,_,_,s,_,he⟩ := good_spec (all_spec hv _ (N.col_lt y))
  have hl : z.normal (z.col y) < count (k+1) q := by rw [← he]; exact N.col_lt _
  rw [eq x,eq y] at h
  by_contra! hne
  have := Nat.mul_le_mul_right (count (k+1) q) (Nat.succ_le_of_lt hne)
  rw [Nat.succ_mul] at this
  omega

theorem column_threshold (hr : Fits M N l) (hp : ps = plans z radius)
    (hv : all (good z ps radius) (count (k+1) q) = true) (hm : Ceiling M cap)
    (cover : ∀ j, target ≤ j+cap → j ≤ radius → j < t → Handled z N ps target keys j)
    (y : F) (hy : Miss N target keys y) : high ps t (z.col y) = true := by
  classical
  let score (b : F) := (get ps (z.col b)).score
  have ex : ∃ i, ∃ b, Miss N target keys b ∧ score b = i := ⟨_,y,hy,rfl⟩
  obtain ⟨b,hb,hb'⟩ := Nat.find_spec ex
  obtain ⟨_,_,hval,hn,s,hs,he⟩ := good_spec (all_spec hv _ (N.col_lt b))
  let x := z.flip s b
  have hx : Miss N target keys x := miss_flip N hb hs
  have hc : z.col x = z.normal (z.col b) := (N.flip_col s b).symm.trans he
  have he' : score x = Nat.find ex := by
    unfold score; rw [hc,← hval]; exact hb'
  have best (p : F) (hy : Miss N target keys p) : score x ≤ score p := by
    rw [he']
    exact Nat.find_min' ex ⟨p,hy,rfl⟩
  have hmin : Minimal z ps x :=
    ⟨best _ (miss_inv N hx),best _ (miss_reflect N hx),best _ (miss_reflect N (miss_inv N hx))⟩
  obtain ⟨ht,b',_,hb'⟩ := split M N hr hp hv x
  have hl : target ≤ (get ps (z.col x)).word.length + cap :=
    hx.1.1.trans (hb'.trans (Nat.add_le_add_left (hm b') _))
  apply decide_eq_true
  refine le_trans ?_ (length_of_score N hp hv x y (best y hy))
  exact le_of_not_gt (fun he => hx.2 (cover _ hl ht he x hx.1 (by rwa [hc]) hmin rfl))

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
