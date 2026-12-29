module

public import ExactDiameters.Frames.Models.FrameSolve
public import FrameFilter

/-! # Choosing the least column of an uncovered orbit -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q target radius : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {b : E} {keys : List ℕ}

theorem good_spec {v : ℕ} (h : good o ps radius v = true) :
    let p := get ps v
    let u := o.normal v
    o.col p.build = v ∧ p.word.length ≤ radius ∧
    p.score = (get ps u).score ∧ o.normal u = u ∧
    ∃ s < signs k, o.col (o.flip s (o.column v)) = u := by
  simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,
    List.mem_range,and_assoc] at h
  exact h

def Minimal (o : Ops k q E) (ps : Plans k q E) (y : E) : Prop :=
  let v := (get ps (o.col y)).score
  v ≤ (get ps (o.col (o.inv y))).score ∧ v ≤ (get ps (o.col (o.mirror y))).score ∧
  v ≤ (get ps (o.col (o.mirror (o.inv y)))).score

namespace Model

variable (M : Model o)

def Named (keys : List ℕ) (g : E) : Prop :=
  ∃ t ∈ keys, Represents (M.decode g) (ofKey (k+1) (q+1) t)

theorem named_mirror (h : M.Named keys (o.mirror b)) : M.Named keys b := by
  obtain ⟨t,ht,hr⟩ := h
  exact ⟨t,ht,hr.of_reflect (M.reflection b)⟩

theorem named_inv (h : M.Named keys (o.inv b)) : M.Named keys b := by
  obtain ⟨t,ht,hr⟩ := h
  rw [M.inverse] at hr
  exact ⟨t,ht,hr.of_inv⟩

theorem named_flip {s : ℕ} (hs : s < signs k) (h : M.Named keys (o.flip s b)) :
    M.Named keys b := by
  obtain ⟨t,ht,hr⟩ := h
  exact ⟨t,ht,hr.of_signs _ (M.conjugate s hs b)⟩

theorem exceptional_named [BEq E] [LawfulBEq E] (h : exceptional o keys b = true) :
    M.Named keys b := by
  obtain ⟨t,ht,ha⟩ := List.any_eq_true.mp h
  obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp ha
  have he := undo_signs _ (M.conjugate s (List.mem_range.mp hs) (o.read t))
  rw [M.read_key,M.restore] at he
  refine ⟨t,ht,M.decode (o.flip s (M.pack (ofKey (k+1) (q+1) t))),M.colors s,?_,he⟩
  simp only [Bool.or_eq_true,beq_iff_eq,M.read_key] at hh
  rcases hh with ((rfl|rfl)|rfl)|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (by rw [M.reflection,reflect_reflect])))
  · exact Or.inr (Or.inl (by rw [M.inverse,inv_inv]))
  · exact Or.inr (Or.inr (Or.inr (by rw [reflected_inverse (M.reflection _),
      M.inverse,inv_inv,reflect_reflect])))

theorem least_uncovered (hv : all (good o ps radius) (count k q) = true)
    (hb : High target (M.decode b)) (hn : ¬M.Named keys b) :
    ∃ y : E, High target (M.decode y) ∧ ¬M.Named keys y ∧
      o.normal (o.col y) = o.col y ∧ Minimal o ps y := by
  classical
  let score (x : E) := (get ps (o.col x)).score
  have ex : ∃ t, ∃ x, M.len x = M.len b ∧ ¬M.Named keys x ∧ score x = t :=
    ⟨_,b,rfl,hn,rfl⟩
  obtain ⟨x,hx,hxn,hp⟩ := Nat.find_spec ex
  obtain ⟨_,_,hs,hu,s,hs',he⟩ := good_spec (all_spec hv _ (M.col_lt x))
  have he' : o.col (o.flip s x) = o.normal (o.col x) := (M.flip_col s x).symm.trans he
  let y := o.flip s x
  have hy : M.len y = M.len b := (M.len_flip s hs' x).trans hx
  have hyn : ¬M.Named keys y := fun h => hxn (M.named_flip hs' h)
  have hy' : score y = Nat.find ex := by
    unfold score y; rw [he', ← hs]; exact hp
  have best (z : E) (h : M.len z = M.len y) (hnz : ¬M.Named keys z) :
      score y ≤ score z := by
    rw [hy']
    exact Nat.find_min' ex ⟨z,h.trans hy,hnz,rfl⟩
  refine ⟨y,?_,hyn,?_,?_,?_,?_⟩
  · unfold len at hy
    rwa [High,hy]
  · unfold y; rw [he', hu]
  · exact best _ (M.len_inv y) (fun h => hyn (M.named_inv h))
  · exact best _ (M.len_mirror y) (fun h => hyn (M.named_mirror h))
  · exact best _ ((M.len_mirror _).trans (M.len_inv y))
      (fun h => hyn (M.named_inv (M.named_mirror h)))

end Model

end UnitriangularModularDiameter.Exact.Frames
