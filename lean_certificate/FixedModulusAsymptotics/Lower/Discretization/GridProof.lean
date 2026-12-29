module

public import FixedModulusAsymptotics.Lower.Discretization.GridCheck
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Traces

namespace Path

open Finset

namespace Raw

set_option maxHeartbeats 600000


namespace Book

variable (b : Book)


variable (g : b.toInput.good) (h : b.ok = true) (hp : b.pass = true)

theorem r_lt : ∀ h : b.ok = true, (b.scale g h).r < 1 := by
  intro h
  change (b.r:ℝ) < 1
  exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2.1

theorem scale_size (i : ℕ) : (b.scale g h).size i = (b.size i : ℝ) := by
  simp [scale,Scale.size,size]

theorem w_step (i : ℕ) (hi : b.L ≤ i) :
    (b.scale g h).w i + (b.scale g h).r^i*(b.scale g h).t i/2 ≤
      (b.scale g h).w (i+1) := by
  have he : (b.r:ℝ) < 1 := b.r_lt g h
  simp only [scale,b.above i hi,b.above (i+1) (by omega),b.flat _ hi,pow_succ]
  apply le_of_eq
  field_simp
  ring

theorem resolvents (i : ℕ) : (b.scale g h).resolvent i := by
  have hy : (b.toInput.data g).y = (b.y:ℝ) := by simp [Input.data,y]
  simp only [Scale.resolvent,scale,hy]
  by_cases hi : i ≤ b.L
  · rw [b.below i hi]
    exact_mod_cast (b.ok_part h i hi).2.2.2
  have hr : (b.r:ℝ) < 1 := b.r_lt g h
  have hc : 0 < (b.C:ℝ) := (b.scale g h).hC
  have he : 0 < (b.t b.L : ℝ) := (b.scale g h).ht _
  have hx : 0 < (b.r:ℝ) := (b.scale g h).hr
  have hy' : 0 ≤ (b.y:ℝ) := by rw [← hy]; exact (b.toInput.data g).hy
  have hh : (1:ℝ) ≤ (b.C:ℝ) * (1-(b.y:ℝ)*b.C*b.ceiling) := by
    exact_mod_cast (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2.2.2.2.2.2
  rw [b.full _ (by omega),Rat.cast_one,mul_one,b.above i (by omega)]
  exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by have := sub_pos.mpr hr; positivity))
      (mul_nonneg hy' hc.le)) _) hc.le)

theorem star_data {n : ℕ} (hn : 0 < n) (hh : b.star n = true) :
    (∀ i ∈ (range n).erase 0, b.w i < b.w n) ∧
    1 + ∑ i ∈ (range n).erase 0, b.term n i ≤ b.w n := by
  unfold star at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨hw,ht⟩ := hh
  constructor
  · intro i hi
    obtain ⟨hi0,hi'⟩ := mem_erase.mp hi
    exact (of_decide_eq_true (all_spec hw i (mem_range.mp hi'))).resolve_left hi0
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    ← add_sum_erase _ _ (mem_range.mpr hn)] at ht
  simp only [ite_true,zero_add] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem term_real (n i : ℕ) :
    ((b.r:ℝ)^i * b.t i)^2 / (4*((b.w n:ℝ)-b.w i)) ≤ (b.term n i:ℝ) := by
  have hh : (↑((b.r^i * b.t i)^2 / (4*(b.w n - b.w i)) : ℚ) : ℝ) ≤ (b.term n i:ℝ) :=
    Rat.cast_le.mpr (le_up _)
  push_cast at hh
  exact hh

include hp in
theorem stars (n : ℕ) (hn : 0 < n) (hn' : n ≤ b.L) : (b.scale g h).Star n := by
  have hh : b.star n = true := by
    simpa only [show n-1+1 = n by omega] using
      all_spec (Bool.and_eq_true_iff.mp hp).1 (n-1) (by omega)
  obtain ⟨hw,ht⟩ := b.star_data hn hh
  apply Scale.star_start _ hn
  · intro i hi
    obtain ⟨hi0,hi'⟩ := mem_erase.mp hi
    have hh := mem_range.mp hi'
    have hwi := hw i (mem_erase.mpr ⟨hi0,hi'⟩)
    simp only [scale,b.below _ hn',b.below i (by omega)]
    exact_mod_cast hwi
  have he := (Rat.cast_le (K := ℝ)).mpr ht
  rw [Rat.cast_add,Rat.cast_one,Rat.cast_sum] at he
  simp only [scale,b.below _ hn']
  refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) he
  intro i hi
  obtain ⟨hi0,hi'⟩ := mem_erase.mp hi
  rw [b.below i ((mem_range.mp hi').le.trans hn')]
  exact b.term_real n i


noncomputable def q (n i : ℕ) : ℝ := (b.progress n (min i n)).1

include hp in
theorem steps (n : ℕ) (hn : 8 < n) (hn' : n ≤ 2*b.L) :
    (∀ i, 0 ≤ b.q n i) ∧ (b.scale g h).QTest n (b.q n) := by
  have hh := b.progress_ok hp n hn hn'
  constructor
  · intro i
    unfold q
    generalize he : min i n = j
    cases j with
    | zero => simp [progress]
    | succ j => exact_mod_cast (b.step_ok hh j (by omega)).2.2
  intro i hi
  have hv := b.step_ok hh i hi
  simp only [q,scale,Scale.gain,min_eq_left hi.le,min_eq_left (show i+1 ≤ n from hi)]
  exact ⟨by exact_mod_cast hv.1,by exact_mod_cast hv.2.1⟩

theorem middle_value (hL : 0 < b.L) :
    b.q (2*b.L) b.L = (b.scale g h).Threshold b.L := by
  have hh : (b.progress (2*b.L) b.L).1 = b.threshold := by
    conv_lhs =>
      arg 1
      arg 3
      rw [← Nat.sub_add_cancel hL]
    simp [progress,next,show b.L-1+1 = b.L by omega]
  simp only [q,show min b.L (2*b.L) = b.L by omega,hh,threshold,Scale.Threshold,scale]
  push_cast
  rfl

include h hp in
theorem conclusion (w : Table)
    (hi : all 8 (fun i => b.toInput.seed w (i+1) (b.size (i+1))) = true) :
    Envelope (b.toInput.data g).z (b.toInput.data g).y := by
  let s := b.scale g h
  have hL := g.2.2.2.2.1
  have h0 := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2.2.2
  apply s.finite_envelope (L := b.L)
  refine ⟨by omega,b.r_lt g h,?_,?_,?_,?_,b.w_step g h,b.resolvents g h,
    b.stars g h hp,?_,?_,?_⟩
  · simp [s,scale,h0.1]
  · simp [s,scale,below,h0.2.1]
  · intro i he
    simp [s,scale,b.flat i he]
  · intro i he
    simp [s,scale,b.full i he]
  · simp only [s,scale]
    exact_mod_cast h0.2.2.1
  · intro i hi0 hi'
    by_cases h8 : i ≤ 8
    · left
      have hh : b.toInput.seed w i (b.size i) = true := by
        simpa [show i-1+1 = i by omega] using all_spec hi (i-1) (by omega)
      have he := b.scale_size g h i
      unfold s
      rw [he]
      exact b.toInput.seed_spec g (he ▸ (b.scale g h).size_pos i |>.le) hh
    exact Or.inr ⟨b.q i,b.steps g h hp i (by omega) hi'.le⟩
  obtain ⟨hpos,hq⟩ := b.steps g h hp (2*b.L) (by omega) le_rfl
  exact ⟨_,hpos,b.middle_value g h (by omega),hq⟩


end Book

end Raw

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
