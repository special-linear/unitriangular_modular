module

public import JointProduct

/-! # Indexing pairs of admissible boundary vectors -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Joint

set_option autoImplicit false

variable {E F : Type} {k q t m n i j : Nat} {ps : Plans (k+1) q F}
    {l : List Nat} {p : Point} {u : Arithmetic E} {r : Coordinates E F}

theorem vector_mem {x : Nat} (hx : x < count (k+1) q) (h : high ps t x = true) :
    x/(q+1) ∈ vectors ps t := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr ?_,List.any_eq_true.mpr ⟨x%(q+1),
    List.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)),?_⟩⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
    rwa [count,← Nat.pow_succ]
  · rwa [Nat.mod_add_div]

theorem vector_lt (hi : i ∈ vectors ps t) : i < count k q :=
  List.mem_range.mp (List.mem_filter.mp hi).1

theorem lookup_idx (f : Point → E) (hi : i < n) :
    (directory l m n f).lookup[i]! = l.idxOf i := by
  simp [directory,getElem!_pos,hi]

theorem keys_idx (f : Point → E) (hi : i ∈ l) :
    (directory l m n f).keys[l.idxOf i]! = i := by
  simp [directory,getElem!_pos,List.idxOf_lt_length_of_mem hi,List.getElem_idxOf]

theorem data_idx [Inhabited E] (f : Point → E)
    (hv : p.v ∈ l) (hs : p.s ∈ l) (ha : p.a < m) :
    (directory l m n f).data[l.idxOf p.v]![l.idxOf p.s]![p.a]! = f p := by
  simp [directory,getElem!_pos,List.idxOf_lt_length_of_mem hv,List.idxOf_lt_length_of_mem hs,
    List.getElem_idxOf,ha]

def both (l : List Nat) (x y : Nat) : Pair := ⟨l.idxOf x,l.idxOf y⟩

theorem image_mem {b : E} {lv : List Nat} (f : Point → Actions k E)
    (hi : i ∈ vectors ps t) (hj : j ∈ vectors ps t)
    (hv : i ∈ lv) (he : u.col b (r.negate i) = j) :
    both (vectors ps t) i j ∈
      images u (directory (vectors ps t) (q+1) (count k q) f) b (probes r lv) := by
  let l := vectors ps t
  let d := directory l (q+1) (count k q) f
  let step := fun (pairs : List Pair) (x : Probe E) =>
    let k := d.lookup[u.col b x.neg]!
    if k < d.keys.size then Pair.mk d.lookup[x.key]! k :: pairs else pairs
  have preserve (xs : List (Probe E)) (acc : List Pair) (ha : both l i j ∈ acc) :
      both l i j ∈ xs.foldl step acc := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply ih
      dsimp only [step]
      split
      · exact List.mem_cons.mpr (Or.inr ha)
      exact ha
  obtain ⟨l₁,l₂,h⟩ := List.append_of_mem hv
  rw [h,probes,List.map_append,List.map_cons,images,List.foldl_append,List.foldl_cons]
  apply preserve
  have hj' : l.idxOf j < d.keys.size := by
    simpa [d,directory] using (List.idxOf_lt_length_of_mem hj)
  dsimp only [step,d]
  rw [he,lookup_idx _ (vector_lt hj),lookup_idx _ (vector_lt hi),ite_eq_left hj']
  exact List.mem_cons.mpr (Or.inl rfl)

end UnitriangularModularDiameter.Exact.Frames.Relay.Joint
