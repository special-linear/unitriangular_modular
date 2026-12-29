module

public import FrameCluster
public import ExactDiameters.Frames.Reduction.FrameLifted

/-! # Completeness of grouping by a common column -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {α β : Type} {col : β → ℕ} {key : α → β} {cost : α → ℕ}

private def Found (col : β → ℕ) (key : α → β) (cost : α → ℕ) (x : α)
    (b : List (Bucket β α)) :=
  ∃ d ∈ b, col d.sample = col (key x) ∧ d.floor ≤ cost x ∧ x ∈ d.members

private theorem after_insert {l : List (Bucket β α)} {x y : α}
    (h : x = y ∨ Found col key cost x l) : Found col key cost x (insert col key cost l y) := by
  cases l with
  | nil =>
    simp [Found] at h
    subst x
    exact ⟨_,List.mem_cons_self,rfl,le_rfl,List.mem_cons_self⟩
  | cons d l =>
    rw [insert]
    split
    · rename_i he
      rcases h with rfl|⟨a,ha,ha₁,ha₂,ha₃⟩
      · exact ⟨_,List.mem_cons_self,eq_of_beq he,min_le_right _ _,List.mem_cons_self⟩
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨_,List.mem_cons_self,ha₁,(min_le_left _ _).trans ha₂,List.mem_cons_of_mem _ ha₃⟩
      · exact ⟨a,List.mem_cons_of_mem _ ha,ha₁,ha₂,ha₃⟩
    · rcases h with rfl|⟨a,ha,ha₁,ha₂,ha₃⟩
      · exact ⟨_,List.mem_cons_self,rfl,le_rfl,List.mem_cons_self⟩
      · exact ⟨a,List.mem_cons_of_mem _ ha,ha₁,ha₂,ha₃⟩

theorem in_bucket {xs : List α} {x : α} (col : β → ℕ) (key : α → β) (cost : α → ℕ)
    (h : x ∈ xs) :
    ∃ d ∈ buckets col key cost xs, col d.sample = col (key x) ∧
      d.floor ≤ cost x ∧ x ∈ d.members := by
  suffices H : ∀ l, x ∈ xs ∨ Found col key cost x l →
      Found col key cost x (xs.foldl (insert col key cost) l) from H [] (Or.inl h)
  clear h
  induction xs with
  | nil => intro l hl; exact hl.resolve_left (by simp)
  | cons y ys ih =>
    intro l hl
    apply ih
    rw [List.mem_cons] at hl
    rcases hl with (h|h)|h
    · exact Or.inr (after_insert (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (after_insert (Or.inr h))

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)

include N in
theorem mirror_mul (a b : F) : z.mirror (z.mul a b) = z.mul (z.mirror b) (z.mirror a) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse N.pack N.decode from N.encode)
  apply matrix_injective
  rw [N.reflection, N.product, N.product]
  change reflect (matrix (N.decode a) * matrix (N.decode b)) =
    matrix (N.decode (z.mirror b)) * matrix (N.decode (z.mirror a))
  rw [reflect_mul,N.reflection,N.reflection]

include N in
theorem test_section {x : Offer F} {xs : List (Offer F)} {v : F}
    (hu : Agrees z u) (hv : z.col v = 0) (hn : o.normal (z.row v) = z.row v)
    (hx : x ∈ xs) (ha : x.reverse = z.mirror x.back) (hb : x.face = z.mirror x.build)
    (hr : x.cost ≤ (get ps (z.col (z.mirror (z.mul v x.back)))).score)
    (hi : x.cost ≤ (get ps (z.col (z.mul v x.back))).score)
    (hj : x.cost ≤ (get ps (z.col (z.mirror (z.mul x.build (z.inv v))))).score)
    (hl : (sectionAt o z u ps xs (z.row v)).all
      (testBlock u ps accept v (z.inv v) (z.mirror (z.inv v))) = true) :
    accept (z.mul x.build (z.inv v)) = true := by
  simp only [sectionAt,hn,beq_self_eq_true,↓reduceIte] at hl
  have he : x ∈ xs.filter (fun y =>
      decide (y.cost ≤ (get ps (u.col y.reverse (z.mirror (z.join 0 (z.row v))))).score)) := by
    refine List.mem_filter.mpr ⟨hx,?_⟩
    rw [decide_eq_true_eq,ha,hu.col,← mirror_mul N,N.inverse_row hv]
    exact hr
  obtain ⟨d,hd,hdc,hdf,hx'⟩ := in_bucket z.col Offer.back Offer.cost he
  obtain ⟨e,he,hec,hef,hx''⟩ := in_bucket z.col Offer.face Offer.cost hx'
  have hl' := List.all_eq_true.mp hl _ (List.mem_map_of_mem (f := fun b =>
    (⟨b.sample,b.floor,buckets z.col Offer.face Offer.cost b.members⟩ : Block F)) hd)
  simp only [testBlock,hu.col,col_law N hdc,Bool.or_eq_true,decide_eq_true_eq] at hl'
  have h' := List.all_eq_true.mp (hl'.resolve_left (hdf.trans hi).not_gt) _ he
  rw [mirror_mul N,← hb] at hj
  simp only [col_law N hec,Bool.or_eq_true,decide_eq_true_eq] at h'
  have h'' := List.all_eq_true.mp (h'.resolve_left (hef.trans hj).not_gt) _ hx''
  simp only [hu.mul,Bool.or_eq_true,decide_eq_true_eq] at h''
  exact h''.resolve_left (not_or.mpr ⟨hi.not_gt,hj.not_gt⟩)

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
