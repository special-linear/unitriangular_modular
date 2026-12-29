module

public import FrameQuick
public import ExactDiameters.Frames.Reduction.FrameRelayCover

/-! # Sound length bounds from precomputed clearing products -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay

set_option autoImplicit false

variable {k q n t radius cap budget : ℕ} {E : Type} {o : Ops k q E}
    {ps : Plans k q E} {c : Chart} {a : ByteArray} {b : E} {u : Arithmetic E}
    {w : Paths k q E} (M : Model o)

structure Agrees (o : Ops k q E) (u : Arithmetic E) : Prop where
  row : ∀ b g, u.row b g = o.row (o.mul b g)
  block : ∀ b g, u.block b g = o.block (o.mul b g)
  col : ∀ b g, u.col b g = o.col (o.mul b g)
  mul : ∀ b g, u.mul b g = o.mul b g
  join : ∀ h r, o.mul (o.join h 0) (o.join 0 r) = o.join h r

def Realized (w : Paths k q E) :=
  ∀ b, ∀ v ∈ atV w (o.col b), M.len v.clear ≤ v.cost ∧ o.col (o.mul v.clear b) = 0

include M in
theorem col_law {g h : E} (he : o.col g = o.col h) (v : E) :
    o.col (o.mul v g) = o.col (o.mul v h) := by
  have hc : lastColumn (M.decode g) = lastColumn (M.decode h) := by
    rwa [← M.col_eq,M.encode,M.encode]
  have hu := lastColumn_mul (M.decode v) hc
  rwa [← M.product,← M.product,← M.col_eq,M.encode,M.encode] at hu

theorem compressed [BEq E] {l : List (Cut k E)} {v : Cut k E} (hv : v ∈ compress l) : v ∈ l := by
  induction l with
  | nil => simp [compress] at hv
  | cons x l ih =>
    rw [compress,List.foldr_cons] at hv
    split at hv
    · exact List.mem_cons.mpr (Or.inr (ih hv))
    exact List.mem_cons.mpr ((List.mem_cons.mp hv).imp id ih)

theorem choices_realized [BEq E] (hs : all (good o ps radius) (count k q) = true) (n : ℕ) :
    Realized M (choices o ps radius n) := by
  intro b v hv
  obtain ⟨hc,_⟩ := good_spec (all_spec hs _ (M.col_lt b))
  simp only [choices,atV_ofFn _ (M.col_lt b),paths,List.mem_filter,beq_iff_eq] at hv
  refine ⟨?_,(col_law M hc.symm _).trans hv.2⟩
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (compressed hv.1)
  exact M.run_le _

theorem trim_realized (hw : Realized M w) (n : ℕ) : Realized M (trim w n) := by
  intro b v hv
  rw [trim,atV_ofFn _ (M.col_lt b)] at hv
  exact hw b v (List.mem_of_mem_take hv)

theorem cheap_sound (ha : valid o c a cap = true) (hu : Agrees o u) (hw : Realized M w)
    (h : cheap o w (value u c a) budget b = true) : M.len b ≤ budget := by
  obtain ⟨v,hv,he⟩ := List.any_eq_true.mp h
  obtain ⟨hl,hz⟩ := hw b v hv
  have hb := M.subgroup_bound ha _ hz
  have hm : M.len b ≤ M.len v.clear + M.len (o.mul v.clear b) := M.enc.undo_le _ _
  rw [decide_eq_true_eq,value,hu.block,hu.row] at he
  change estimate o c a (o.mul v.clear b) + v.cost ≤ budget at he
  omega

theorem quick_sound (ha : valid o c a cap = true) (hu : Agrees o u) (hw : Realized M w)
    (h : quick o w (value u c a) budget b = true) : M.len b ≤ budget := by
  simp only [quick,Bool.or_eq_true] at h
  rcases h with (h|h|h)|h <;>
    simpa only [M.len_inv,M.len_mirror] using cheap_sound M ha hu hw h

theorem close_sound (ha : valid o c a cap = true) (hu : Agrees o u) (hw : Realized M w)
    {d : ℕ} (h : close o w (value u c a) budget b d = true) : M.len b ≤ budget := by
  induction d generalizing b budget with
  | zero => rw [close] at h; exact quick_sound M ha hu hw h
  | succ d ih =>
    rw [close,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    rcases h with h|⟨hb,h|h⟩
    · exact quick_sound M ha hu hw h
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

include M in
theorem delta_product (hu : Agrees o u) (hb : o.col b = 0) (p : Lift k E) :
    u.mul (delta o p (o.row b)) (o.inv (o.join (o.block b) 0)) = o.mul p.build (o.inv b) := by
  have he := (hu.join (o.block b) (o.row b)).trans (M.join_eta hb)
  apply Function.LeftInverse.injective (show Function.LeftInverse M.pack M.decode from M.encode)
  rw [hu.mul,delta,M.product,M.product,M.inverse,M.inverse,M.product,M.inverse,
    mul_assoc,← mul_inv_rev,← M.product,he]

theorem visit_sound {target : ℕ} {f passed : E → Bool} (hu : Agrees o u)
    (h : ∀ y, target ≤ M.len y → passed y = true → restore o f y = true) :
    VisitSound M ps target f (visit o ps u passed) := by
  intro y b hb hy hl he hv
  simp only [visit,delta_product M hu hb,he,Bool.or_eq_true,decide_eq_true_eq] at hv
  exact h y hl (hv.resolve_left hy.2.1.not_gt)

end UnitriangularModularDiameter.Exact.Frames.Relay
