module

public import FixedModulusAsymptotics.Signal
public meta import FixedModulusAsymptotics.Signal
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

namespace Sweep

open Binary Finset


namespace Three

open Track

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

open Signal

theorem unit_sum : ∀ a : R, ∑ t : R, (if mag (a+t) = 1 then 1 else 0 : ℕ) = 2 := by native_decide
theorem nz_sum : ∀ a : R, ∑ t : R, nz (a+t) = 2 := by native_decide
theorem good_sum : ∀ a b t : R, nz a ≤ ∑ u : R, good a (b+u) t := by native_decide

theorem edge {x y : V d} (hx : x ≠ 0) (hy : y ≠ 0) (t : R) :
    4*Fintype.card (V d) ≤ 3*(∑ w, (2*hit (dot w) x y + 6*good (dot w x) (dot w y) t)) := by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  obtain ⟨u,hu⟩ := dual hx
  by_cases hp : y = dot u y • x
  · have eq (w : V d) : dot w x • y = dot w y • x := by
      conv => lhs; rw [hp]
      conv => rhs; rw [hp]
      rw [dot_smul,smul_smul,mul_comm]
    have h := uniform hx (fun a => if mag a = 1 then 1 else 0) unit_sum
    simp only [hit,eq,hy,ne_eq,not_false_eq_true,and_self,and_true]
    linarith [Nat.zero_le (∑ w, good (dot w x) (dot w y) t)]
  have he : y - dot u y • x ≠ 0 := sub_ne_zero.mpr hp
  obtain ⟨w,hw⟩ := dual he
  let v := w + (-dot w x) • u
  have hv : dot v x = 0 := by unfold v; rw [dot_shift,hu]; ring
  have hv' : dot v y = 1 := by
    have e : dot w (y - dot u y • x) = dot w y - dot w (dot u y • x) := by
      simp [dot,mul_sub,sum_sub_distrib]
    rw [e,dot_smul] at hw
    unfold v; rw [dot_shift]
    rw [← hw]; ring
  have hl := line (fun a => good (dot a x) (dot a y) t) v
  have hh : ∑ a, nz (dot a x) ≤ 3 * ∑ a, good (dot a x) (dot a y) t := by
    rw [← hl]
    simp only [dot_shift,hv,hv',mul_zero,add_zero,mul_one]
    exact sum_le_sum fun _ _ => good_sum _ _ _
  have := uniform hx nz nz_sum
  linarith [Nat.zero_le (∑ w, hit (dot w) x y)]

def reward (g : G) (s : Finset I) (l : List I) (w : V d) :=
  visible g s l w + 2*(signals g s l).resets w + 6*(signals g s l).gains w

theorem total (g : G) (s : Finset I) (l : List I) :
    2*support (cols g s l)*Fintype.card (V d) ≤
      (∑ w, reward g s l w) + 2*live (signals g s l).key * Fintype.card (V d) := by
  induction l using List.reverseRecOn with
  | nil => simp [cols,support]
  | append_singleton l a ih =>
    let x := (signals g s l).key
    let y := vec g s a
    let t := (signals g s l).form (C g a)
    have h1 : support (cols g s (l++[a])) = support (cols g s l) + live y := by
      simp [cols,support,y]
    have h2 (w : V d) : reward g s (l++[a]) w = reward g s l w +
        nz (dot w y) + (2*hit (dot w) x y+6*good (dot w x) (dot w y) t) := by
      simp [reward,visible,cols,snoc,Signal.add,x,y,t]; ring
    simp only [h1,h2,snoc,Signal.add]
    rw [sum_add_distrib,sum_add_distrib]
    change 2*(support (cols g s l)+live y)*_ ≤ _ + 2*live (if y = 0 then x else y)*_
    change _ ≤ _ + 2*live x*_ at ih
    by_cases hy : y = 0
    · rw [ite_eq_left hy,show live y = 0 by simp [hy,live],add_zero]
      omega
    rw [ite_eq_right hy,show live y = 1 by simp [hy,live]]
    by_cases hx : x = 0
    · rw [show live x = 0 by simp [hx,live]] at ih
      linarith [Nat.zero_le (∑ w, nz (dot w y)), Nat.zero_le
        (∑ w, (2*hit (dot w) x y+6*good (dot w x) (dot w y) t))]
    rw [show live x = 1 by simp [hx,live]] at ih
    linarith [edge hx hy t,uniform hy nz nz_sum]

theorem visible_sum (g : G) (s : Finset I) (l : List I) :
    3*∑ w, visible g s l w = 2*support (cols g s l)*Fintype.card (V d) := by
  induction l with
  | nil => simp [visible,support,cols]
  | cons a l ih =>
    have he (w : V d) : visible g s (a::l) w = nz (dot w (vec g s a)) + visible g s l w := rfl
    have hh : support (cols g s (a::l)) = live (vec g s a) + support (cols g s l) := rfl
    simp only [he,sum_add_distrib,hh]
    by_cases ha : vec g s a = 0
    · simpa [ha,nz,live] using ih
    rw [show live (vec g s a) = 1 by simp [ha,live]]
    linarith [uniform ha nz nz_sum]

theorem many (g : G) (s : Finset I) (l : List I) (h : 1 < support (cols g s l)) :
    ∃ w, (∃ i ∈ s, w i ≠ 0) ∧ 2*support (cols g s l) ≤ reward g s l w + 2 := by
  obtain ⟨w,_,hw⟩ := exists_max_image univ (reward g s l) univ_nonempty
  have hh : ∑ v, reward g s l v ≤ ∑ _v : V d, reward g s l w := sum_le_sum hw
  rw [sum_const,card_univ,smul_eq_mul] at hh
  have hh' : 2*support (cols g s l) ≤ reward g s l w + 2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card (V d) from Fintype.card_pos)
    have hl : live (signals g s l).key ≤ 1 := by unfold live; split <;> omega
    linarith [total g s l,Nat.mul_le_mul_right (Fintype.card (V d)) hl]
  refine ⟨w,?_,hh'⟩
  by_contra! h0
  have h1 (a : I) : dot w (vec g s a) = 0 := by
    apply sum_eq_zero
    intro b _
    by_cases hb : b ∈ s
    · rw [h0 _ hb,zero_mul]
    simp [vec,hb]
  have h2 (xs : List I) : reward g s xs w = 0 := by
    induction xs using List.reverseRecOn with
    | nil => simp [reward,signals,visible,cols,empty]
    | append_singleton xs a ih =>
      have hh (x : V d) : hit (dot w) x (vec g s a) = 0 := by
        unfold hit
        split
        · rename_i h
          obtain ⟨hm,hx,he⟩ := h
          have hn : dot w x ≠ 0 := by
            intro hh
            rw [hh] at hm
            exact absurd hm (by decide)
          rw [h1,zero_smul] at he
          exact (hx ((smul_eq_zero.mp he).resolve_left hn)).elim
        rfl
      simpa [reward,signals,visible,cols,Signal.add,nz,hh,good,h1] using ih
  have := h2 l
  omega

/-- At most one of the translates by coordinate vectors vanishes on
the active rows. The resulting factor 21/20 is sufficient in the
sparse case. -/
theorem few (g : G) (s : Finset I) (l : List I) (hs : 21 ≤ s.card) :
    ∃ w, (∃ i ∈ s, w i ≠ 0) ∧ 10*visible g s l w ≤ 7*support (cols g s l) := by
  by_contra! h
  let T := support (cols g s l)
  let δ : I → V d := fun a b => if a = b then 1 else 0
  have h1 (w : V d) : 7*T*(s.card-1) < ∑ a ∈ s, 10*visible g s l (w+δ a) := by
    let u := s.filter (fun a => ∃ i ∈ s, (w+δ a) i ≠ 0)
    have hb : (s \ u).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
      obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
      by_contra hn
      have hwa : (w+δ a) b = 0 := by
        by_contra he; exact ha' (mem_filter.mpr ⟨ha,b,hb,he⟩)
      have hwb : (w+δ b) b = 0 := by
        by_contra he; exact hb' (mem_filter.mpr ⟨hb,b,hb,he⟩)
      simp [δ,hn] at hwa
      simp [δ,hwa] at hwb
    have hu : u ⊆ s := filter_subset _ _
    rw [card_sdiff_of_subset hu] at hb
    have hh := sum_lt_sum_of_nonempty (s := u) (card_pos.mp (by omega)) (fun a ha =>
      h _ (mem_filter.mp ha).2)
    rw [sum_const,smul_eq_mul,mul_comm] at hh
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (7*T) (by omega : s.card-1 ≤ u.card))
      (lt_of_lt_of_le hh (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)))
  have ht := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun w _ => h1 w)
  rw [sum_comm (s := univ) (t := s)] at ht
  have he (a : I) : (∑ w, 10*visible g s l (w+δ a)) = 10*∑ w, visible g s l w := by
    rw [← mul_sum]
    exact congrArg (10*·) (Fintype.sum_equiv (Equiv.addRight (δ a)) _ _ (fun _ => rfl))
  simp only [he,sum_const,card_univ,smul_eq_mul] at ht
  have hv := visible_sum g s l
  change _ = 2*T*_ at hv
  obtain ⟨q,hq⟩ : ∃ q, s.card = 21+q := ⟨s.card-21,by omega⟩
  rw [show s.card-1 = 20+q by omega,hq] at ht
  linarith [congrArg (fun n => q*n) hv,Nat.zero_le (q*T*Fintype.card (V d))]

end Three

end Sweep

end UnitriangularModularDiameter.FixedModulus
