module

public import ExactDiameters.Frames.Models.FrameDescent
public import FramePaths

/-! # Correctness of the search for short products -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

variable {k q cap radius : ℕ} {E : Type} {o : Ops k q E} {c : Chart} {a : ByteArray}
    {ps : Plans k q E} {xs : Options k q E} {b : E} {budget : ℕ}

namespace Model

variable (M : Model o)

theorem undo_le (w : Path k) : M.len (run o (undo w)) ≤ w.length := by
  simpa only [undo,List.length_map,List.length_reverse] using M.run_le (undo w)

theorem plan_cost (hp : ps = plans o radius) (v : ℕ) :
    M.len (get ps v).build ≤ (get ps v).word.length ∧
    M.len (get ps v).clear ≤ (get ps v).word.length := by
  simp only [hp,get,plans,Vector.getElem_ofFn,plan]
  exact ⟨M.undo_le _,M.run_le _⟩

theorem cut_cost (hx : xs = options o radius) {v : ℕ} (hv : v < count k q)
    {u : Cut k E} (hu : u ∈ atV xs v) : M.len u.clear ≤ u.cost := by
  rw [hx,options,atV_ofFn _ hv] at hu
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
  exact M.run_le w

theorem clears_sound (ha : valid o c a cap = true) {u : Cut k E} (hu : M.len u.clear ≤ u.cost)
    (h : clears o c a b budget u = true) : M.len b ≤ budget := by
  simp only [clears,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hd := M.subgroup_bound ha _ h.1
  have he : M.len b ≤ M.len u.clear + M.len (o.mul u.clear b) := M.enc.undo_le _ _
  omega

theorem short_sound (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hx : xs = options o radius) (h : short o ps xs c a b budget = true) : M.len b ≤ budget := by
  rw [short,Bool.or_eq_true] at h
  rcases h with h|h
  · exact M.clears_sound ha (u := ⟨_,_⟩) (M.plan_cost hp _).2 h
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp h
  exact M.clears_sound ha (M.cut_cost hx (M.col_lt b) hu) he

theorem test_sound (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hx : xs = options o radius) (h : test o ps xs c a b budget = true) : M.len b ≤ budget := by
  simp only [test,Bool.or_eq_true] at h
  rcases h with (h|h|h)|h <;>
    simpa only [M.len_inv, M.len_mirror] using M.short_sound ha hp hx h

theorem solves_sound (ha : valid o c a cap = true) (hp : ps = plans o radius)
    (hx : xs = options o radius) {depth : ℕ} (h : solves o ps xs c a b budget depth = true) :
    M.len b ≤ budget := by
  induction depth generalizing b budget with
  | zero =>
    rw [solves] at h
    exact M.test_sound ha hp hx h
  | succ depth ih =>
    rw [solves,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    rcases h with h|⟨hb,h|h⟩
    · exact M.test_sound ha hp hx h
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have he : M.len b ≤ M.len (o.move b i) + 1 := M.enc.move_back b i
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
      have := ih hi
      have he : M.len (o.mirror b) ≤ M.len (o.move (o.mirror b) i) + 1 :=
        M.enc.move_back _ i
      rw [M.len_mirror] at he
      omega

end Model

end UnitriangularModularDiameter.Exact.Frames
