module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Offers
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}

variable {L N b t : ℕ} {u v w : ℚ}

variable {x y : List Col} {z : Col} {Z : Columns}

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {F E : Ω → Read}

open Module

abbrev Forms (W : Space) := Module.Dual R W


noncomputable def restrict (W : Space) (f : Read) : Forms W := f.comp W.subtype

/-- On the zero restriction use a read of an unused coordinate so that even
the virtual schedules at rejected samples have a well-defined price floor. -/
theorem lift_exists (h : W ≤ frame a k) (v : Forms W) :
    ∃ f : Read, restrict W f = v ∧ GoodRow ⊤ f := by
  by_cases hv : v = 0
  · refine ⟨LinearMap.proj k,?_,fun _ => 1,by simp,rfl⟩
    rw [hv]
    ext x; exact h x.property k (.inr le_rfl)
  obtain ⟨f,hf⟩ := LinearMap.exists_extend v
  refine ⟨f,hf,?_⟩
  have he : ∃ x : W, v x ≠ 0 := by
    by_contra! h'; exact hv (by ext x; exact h' x)
  obtain ⟨x,hx⟩ := he
  refine ⟨v x • x.val,by simp,?_⟩
  have h₁ : f x = v x := DFunLike.congr_fun hf x
  rw [map_smul,h₁,smul_eq_mul,inv3 _ hx]

noncomputable def liftRead (h : W ≤ frame a k) (v : Forms W) := (lift_exists h v).choose

theorem lift_eval (h : W ≤ frame a k) (v : Forms W) {z : Col} (hz : z ∈ W) :
    liftRead h v z = v ⟨z,hz⟩ :=
  DFunLike.congr_fun (lift_exists h v).choose_spec.1 (⟨z,hz⟩ : W)

theorem lift_good (h : W ≤ frame a k) (v : Forms W) : GoodRow ⊤ (liftRead h v) :=
  (lift_exists h v).choose_spec.2

abbrev Draws (W : Space) := Forms W × Forms W

noncomputable def first (h : W ≤ frame a k) (v : Draws W) := liftRead h v.1
noncomputable def second (h : W ≤ frame a k) (v : Draws W) := liftRead h v.2

theorem shift_first (h : W ≤ frame a k) : Shift W (first h) (second h) := by
  intro f
  refine ⟨Equiv.addRight (restrict W f,0),?_,?_⟩
  · intro x; simp [second]
  intro z hz x; simp only [first,Equiv.coe_addRight,Prod.fst_add,lift_eval h _ hz]; rfl

theorem shift_second (h : W ≤ frame a k) : Shift W (second h) (first h) := by
  intro f
  refine ⟨Equiv.addRight (0,restrict W f),?_,?_⟩
  · intro x; simp [first]
  intro z hz x; simp only [second,Equiv.coe_addRight,Prod.snd_add,lift_eval h _ hz]; rfl

theorem valid (h : W ≤ frame a k) {v : Draws W} (hx : v.1 ≠ 0)
    (hy : ∀ t : R, v.2 ≠ t • v.1) :
    GoodRow W (first h v) ∧ GoodRow (reduce W (first h v)) (second h v) := by
  obtain ⟨x,hx'⟩ : ∃ x : W, v.1 x ≠ 0 := by
    by_contra! h'; exact hx (by ext x; exact h' x)
  let y : W := v.1 x • x
  have he : v.1 y = 1 := by unfold y; rw [map_smul,smul_eq_mul,inv3 _ hx']
  refine ⟨⟨y,y.property,(lift_eval h _ y.property).trans he⟩,?_⟩
  obtain ⟨z,hz,hz'⟩ : ∃ z : W, v.1 z = 0 ∧ v.2 z ≠ 0 := by
    by_contra! hn
    apply hy (v.2 y)
    ext z
    have := hn (z - v.1 z • y) (by simp [he])
    simp at this
    simpa [mul_comm] using sub_eq_zero.mp this
  let w : W := v.2 z • z
  have hw : v.1 w = 0 := by simp [w,hz]
  have hw' : v.2 w = 1 := by unfold w; rw [map_smul,smul_eq_mul,inv3 _ hz']
  exact ⟨w,⟨w.property,(lift_eval h _ w.property).trans hw⟩,(lift_eval h _ w.property).trans hw'⟩

noncomputable abbrev formsType (W : Space) [FiniteDimensional R W] : Fintype (Forms W) :=
  Fintype.ofEquiv _ (finBasis R (Forms W)).equivFun.toEquiv.symm

theorem forms_card (W : Space) [FiniteDimensional R W] [Fintype (Forms W)] :
    finrank R W < Fintype.card (Forms W) := by
  rw [Module.card_eq_pow_finrank (K := R),ZMod.card,Subspace.dual_finrank_eq]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)


open scoped Classical in
noncomputable def mark (x : Draws W) : ℚ :=
  (if x.1 = 0 then 1 else 0) + ∑ t : R, if x.2 = t • x.1 then (1:ℚ) else 0

theorem mark_nonneg (x : Draws W) : 0 ≤ mark x := by
  unfold mark; apply add_nonneg (by split <;> norm_num)
  exact sum_nonneg (fun _ _ => by split <;> norm_num)

theorem marked [Fintype (Forms W)] :
    (∑ x : Draws W, mark x) = 4 * (Fintype.card (Forms W):ℚ) := by
  classical
  unfold mark
  rw [sum_add_distrib,Fintype.sum_prod_type,sum_comm (s := (univ : Finset (Draws W)))]
  have he (t : R) : (∑ x : Draws W, if x.2 = t • x.1 then (1:ℚ) else 0) =
      Fintype.card (Forms W) := by
    rw [Fintype.sum_prod_type]; simp
  rw [sum_comm (s := (univ : Finset (Forms W)))]
  simp [he,ZMod.card]; ring

theorem select [Fintype (Forms W)] (h : W ≤ frame a k)
    (p : Draws W → ℚ) (hp : Pending.avg p ≤ u) (hv : ∀ x, -v ≤ p x)
    (hM : 0 ≤ w) {δ : ℚ} (hm : u+δ+v ≤ w)
    (he : 4*w < Fintype.card (Forms W)*δ) :
    ∃ x, GoodRow W (first h x) ∧ GoodRow (reduce W (first h x)) (second h x) ∧ p x ≤ u+δ := by
  classical
  by_contra! hn
  have hh (x : Draws W) : u+δ ≤ p x + mark x*w := by
    by_cases h₁ : x.1 = 0
    · have h₂ : (1:ℚ) ≤ mark x := by unfold mark; rw [ite_eq_left h₁]; apply le_add_of_nonneg_right; exact sum_nonneg (fun _ _ => by split <;> norm_num)
      linarith [hv x,mul_le_mul_of_nonneg_right h₂ hM]
    by_cases h₂ : ∀ t : R, x.2 ≠ t • x.1
    · obtain ⟨ha,hb⟩ := valid h h₁ h₂
      exact (hn x ha hb).le.trans (le_add_of_nonneg_right (mul_nonneg (mark_nonneg _) hM))
    push Not at h₂
    obtain ⟨t,ht⟩ := h₂
    have hh : (1:ℚ) ≤ mark x := by
      unfold mark; rw [ite_eq_right h₁,zero_add]
      apply le_trans (b := if x.2 = t • x.1 then (1:ℚ) else 0) (by simp [ht])
      exact single_le_sum (f := fun t => if x.2 = t • x.1 then (1:ℚ) else 0)
        (fun _ _ => by positivity) (mem_univ t)
    linarith [hv x,mul_le_mul_of_nonneg_right hh hM]
  have hc : (0:ℚ) < Fintype.card (Forms W) := by exact_mod_cast Fintype.card_pos
  have hsum := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← sum_mul,marked] at hsum
  rw [Pending.avg,div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at hp
  simp only [Draws,Fintype.card_prod,Nat.cast_mul] at hp hsum
  linarith [mul_lt_mul_of_pos_left he hc]


end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
