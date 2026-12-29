module

public import ExactDiameters.Binary.Tower.DuoBits
public import ExactDiameters.Binary.Tower.TowerLength
public import ExactDiameters.Binary.Tower.TowerClimb

/-! # Action on a column and the first row of the inverse -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000

open FixedModulus.Binary

theorem dual_step10 (g : Key) (i : Fin 9) :
    decode (dual10 (move g i)) = decode (move (dual10 g) i.rev) := by
  have hh : X (m := 2) i 1 * X i 1 * decode g = 1 * decode g := by
    rw [mul_assoc,← decode_move,← decode_move,move_twice,one_mul]
  have hi : (X (m := 2) i 1)⁻¹ = X i 1 :=
    (eq_inv_of_mul_eq_one_left (mul_right_cancel hh)).symm
  apply matrix_injective
  rw [dual10,decode_mirror,decode_inverse,decode_move,mul_inv_rev,hi,decode_move]
  change reflect (matrix ((decode g)⁻¹) * matrix (X i 1)) =
    matrix (X i.rev 1) * matrix (decode (dual10 g))
  rw [reflect_mul,reflect_letter,dual10,decode_mirror,decode_inverse]

theorem dual_path10 (g : Key) (w : Path) :
    decode (dual10 (travel g w)) = decode (travel (dual10 g) (w.map Fin.rev)) := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    change decode (dual10 (travel (move g i) w)) =
      decode (travel (move (dual10 g) i.rev) (w.map Fin.rev))
    rw [ih]
    exact travel_congr _ _ _ (dual_step10 g i)

theorem path_col10 (g : Key) (w : Path) :
    col10 (travel g w) = col10 (travel ⟨0,(col10 g).toUInt64⟩ w) := by
  have same (g b : Key) (w : Path) (he : g.v &&& 511 = b.v &&& 511) :
      (travel g w).v &&& 511 = (travel b w).v &&& 511 := by
    induction w generalizing g b with
    | nil => exact he
    | cons i w ih =>
      apply ih (move g i) (move b i)
      simp only [move]
      rw [(elementary i 0 g.v).2.2.2,(elementary i 0 b.v).2.2.2,he]
  exact congrArg UInt64.toNat (same _ _ _ (by simp [col10,Nat.toUInt64,UInt64.and_assoc]))

theorem dual_empty10 (g : Key) (h : col10 (dual10 g) = 0) : wall10 (mirror g) = 0 := by
  have he : decode (inverse (dual10 g)) = decode (mirror g) := by
    apply matrix_injective
    rw [decode_inverse,dual10,reflected_inverse (decode_mirror (inverse g)),decode_inverse,
      inv_inv,decode_mirror]
  have h' : (dual10 g).v &&& 511 = 0 := UInt64.toNat_inj.mp h
  have hc : col10 (mirror g) = 0 := (same_column10 he).symm.trans
    (congrArg UInt64.toNat (empty_inv10 _ h'))
  exact (cut10_empty _ (UInt64.toNat_inj.mp hc)).1

theorem dual_step11 (g : Wide) (i : Fin 10) :
    value11 (dual11 (move11 g i)) = value11 (move11 (dual11 g) i.rev) := by
  have hh : X (m := 2) i 1 * X i 1 * value11 g = 1 * value11 g := by
    rw [mul_assoc,← value11_move,← value11_move,single_back,one_mul]
  have hi : (X (m := 2) i 1)⁻¹ = X i 1 :=
    (eq_inv_of_mul_eq_one_left (mul_right_cancel hh)).symm
  apply matrix_injective
  rw [dual11,value11_mirror,value11_inverse,value11_move,mul_inv_rev,hi,value11_move]
  change reflect (matrix ((value11 g)⁻¹) * matrix (X i 1)) =
    matrix (X i.rev 1) * matrix (value11 (dual11 g))
  rw [reflect_mul,reflect_letter,dual11,value11_mirror,value11_inverse]

theorem dual_path11 (g : Wide) (w : Route) :
    value11 (dual11 (walk g w)) = value11 (walk (dual11 g) (w.map Fin.rev)) := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    change value11 (dual11 (walk (move11 g i) w)) =
      value11 (walk (move11 (dual11 g) i.rev) (w.map Fin.rev))
    rw [ih]
    exact walk_congr _ _ _ (dual_step11 g i)

theorem path_col11 (g : Wide) (w : Route) :
    last (walk g w) = last (walk ⟨0,0,(last g).toUInt64⟩ w) := by
  have h := same_column11 (walk_congr _ _ w (trim_end (front g) g.w))
  change last (walk ⟨g.x,g.v,g.w &&& 1023⟩ w) = last (walk g w) at h
  rw [← h]
  unfold last
  rw [walk_last _ ⟨0,0,(g.w &&& 1023).toNat.toUInt64⟩ _ (by
    simp [Nat.toUInt64])]

theorem dual_empty11 (g : Wide) (h : last (dual11 g) = 0) : wall11 (mirror11 g) = 0 := by
  have he : value11 (inverse11 (dual11 g)) = value11 (mirror11 g) := by
    apply matrix_injective
    rw [value11_inverse,dual11,reflected_inverse (value11_mirror (inverse11 g)),value11_inverse,
      inv_inv,value11_mirror]
  have h' : (dual11 g).w &&& 1023 = 0 := UInt64.toNat_inj.mp h
  have hc : last (mirror11 g) = 0 := (same_column11 he).symm.trans
    (congrArg UInt64.toNat (empty_inv11 _ h'))
  exact (cut11_empty _ (UInt64.toNat_inj.mp hc)).1

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end

/-! ## Soundness of a joint column and inverse-row reduction -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {a : ByteArray} {k : ℕ}

theorem centered11 (g : Wide) (h : last g = 0) (hd : last (dual11 g) = 0) :
    length11 g ≤ size9 (inner11 g) := by
  obtain ⟨hv,hz⟩ := cut11_empty g.w (UInt64.toNat_inj.mp h)
  change wall11 g = 0 at hv
  have he := rebuild11 g
  rw [hv,hz,dual_empty11 _ hd] at he
  rw [length11,← he]
  let b := front (frame11 (inner11 g) 0 0 0)
  apply (base_le b).trans
  unfold b
  rw [← DoubleSweep.len_mirror,vertical11]
  exact (embed_le _).trans (size9_flip _).le

theorem centered10 (ha : labels a = true) (g : Key) (h : col10 g = 0) (hd : col10 (dual10 g) = 0) :
    len g ≤ BinaryBall.distance a (gather (flip (frame10 (inner10 g) 0 0 0).x)).toNat := by
  obtain ⟨hv,hz⟩ := cut10_empty g.v (UInt64.toNat_inj.mp h)
  change wall10 g = 0 at hv
  have he := rebuild10 g
  rw [hv,hz,dual_empty10 _ hd] at he
  rw [len,← he]
  apply (embed_le (frame10 (inner10 g) 0 0 0).x).trans
  rw [← size9_flip]
  exact clear_bound ha (vertical10 _)

theorem use_cut10 (ha : labels a = true) (g : Key) (w : Path)
    (h : works10 (col10 g) (col10 (dual10 g)) w = true)
    (bound : decide ((form w).cost + BinaryBall.distance a
      (gather (flip (frame10 ((form w).action.act (inner10 g)) 0 0 0).x)).toNat ≤ k) = true) :
    len g ≤ k := by
  simp only [works10,Bool.and_eq_true,beq_iff_eq] at h
  have h₁ : col10 (travel g w) = 0 := (path_col10 _ _).trans h.1.1
  have h₂ : col10 (dual10 (travel g w)) = 0 :=
    (same_column10 (dual_path10 g w)).trans ((path_col10 _ _).trans h.1.2)
  have hc := centered10 ha (travel g w) h₁ h₂
  rw [middle10] at hc
  simp only [form,compile_act h.2,decide_eq_true_eq] at bound
  have := short_travel g w
  omega

theorem use_cut11 (ha : labels a = true) (g : Wide) (w : Route)
    (h : works11 (last g) (last (dual11 g)) w = true)
    (bound : (decide ((form w).cost ≤ k) &&
      test9 a ((form w).action.act (inner11 g)) (k-(form w).cost)) = true) :
    length11 g ≤ k := by
  simp only [works11,Bool.and_eq_true,beq_iff_eq] at h
  have h₁ : last (walk g w) = 0 := (path_col11 _ _).trans h.1.1
  have h₂ : last (dual11 (walk g w)) = 0 :=
    (same_column11 (dual_path11 g w)).trans ((path_col11 _ _).trans h.1.2)
  have hc := centered11 (walk g w) h₁ h₂
  rw [middle11] at hc
  rw [Bool.and_eq_true] at bound
  have hl : w.length ≤ k := of_decide_eq_true bound.1
  have hs := bound.2
  simp only [form,compile_act h.2] at hs
  have h₃ := test9_sound ha hs
  have := short_walk g w
  omega

private theorem pick {n i j : ℕ} (f : Fin n → Fin n → List Cut) (hi : i < n) (hj : j < n) :
    seek (n := n) (Vector.ofFn fun a => Vector.ofFn (f a)) i j = f ⟨i,hi⟩ ⟨j,hj⟩ := by
  simp [seek,getElem!_pos,hi,hj]

theorem proposed {n x y t tries : ℕ} {a : ByteArray} {cost : W → ℕ}
    {works : ℕ → ℕ → List (Fin n) → Bool} {c : Cut}
    (h : c ∈ proposals n cost works a t tries x y) :
    ∃ w, works x y w = true ∧ c = form w := by
  unfold proposals at h
  split at h
  · contradiction
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp h
  dsimp only at hi
  split at hi
  · exact ⟨_,by assumption,(Option.some.inj hi).symm⟩
  contradiction

theorem paired10_sound {t tries : ℕ} (ha : labels a = true) {g : Key}
    (h : paired10 a (atlas10 t tries) k g = true) : len g ≤ k := by
  rw [paired10,atlas10,pick _ (col10_lt g) (col10_lt _)] at h
  obtain ⟨c,hc,he⟩ := List.any_eq_true.mp h
  obtain ⟨w,hw,rfl⟩ := proposed hc
  exact use_cut10 ha g w hw he

theorem double10_sound {t tries : ℕ} (ha : labels a = true) {g : Key}
    (h : double10 a (atlas10 t tries) k g = true) : len g ≤ k := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact paired10_sound ha h
  simpa only [DoubleSweep.len_inverse] using paired10_sound ha h

theorem paired11_sound {t tries : ℕ} (ha : labels a = true) {g : Wide}
    (h : paired11 a (atlas11 t tries) k g = true) : length11 g ≤ k := by
  rw [paired11,atlas11,pick _ (last_lt_size g) (last_lt_size _)] at h
  obtain ⟨c,hc,he⟩ := List.any_eq_true.mp h
  obtain ⟨w,hw,rfl⟩ := proposed hc
  exact use_cut11 ha g w hw he

theorem double11_sound {t tries : ℕ} (ha : labels a = true) {g : Wide}
    (h : double11 a (atlas11 t tries) k g = true) : length11 g ≤ k := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact paired11_sound ha h
  simpa only [len_inverse] using paired11_sound ha h

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower

end
