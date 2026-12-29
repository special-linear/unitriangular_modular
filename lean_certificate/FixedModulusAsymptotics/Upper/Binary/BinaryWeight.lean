module

public import FixedModulusAsymptotics.Upper.Binary.BinaryPair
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

namespace Two


open Module

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 2
local notation "M" => (1 : SquareMatrix d 2)


variable {p c j i : Fin (d+1)}


variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- An information set, chosen one coordinate at a time in the
translation space. Fixed coordinates impose no further loss of rank. -/
theorem information (T : Finset I) (K : Space V) (x : Row d) (f : V →ₗ[F] Row d)
    (h : ∀ a ∈ K, (∀ i ∈ T, f a i = 0) → a = 0) :
    ∃ a ∈ K, finrank F K ≤ amount T (x+f a) := by
  induction T using Finset.induction_on generalizing K x with
  | empty =>
    have hk : K = ⊥ := eq_bot_iff.mpr fun a ha => (show a = 0 from h a ha (by simp))
    exact ⟨0,K.zero_mem,by rw [hk]; simp⟩
  | @insert i T hi ih =>
    let g : Form V := (LinearMap.proj i).comp f
    have hh : ∀ a ∈ cut K g, (∀ t ∈ T, f a t = 0) → a = 0 := by
      intro a ha he
      apply h a ha.1
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact ha.2
      exact he _ ht
    by_cases hz : K ≤ LinearMap.ker g
    · rw [show cut K g = K from inf_eq_left.mpr hz] at hh
      obtain ⟨a,ha,hw⟩ := ih K x hh
      exact ⟨_,ha,by unfold amount at *; rw [sum_insert hi]; omega⟩
    obtain ⟨a,ha,he⟩ : ∃ a ∈ K, x i + f a i = 1 := by
      by_cases h0 : x i = 0
      · obtain ⟨a,ha,hh⟩ := active hz
        exact ⟨a,ha,by rw [h0,zero_add]; exact hh⟩
      exact ⟨0,K.zero_mem,by simp [(show ∀ z : F, z ≠ 0 → z = 1 by decide) _ h0]⟩
    obtain ⟨b,hb,hw⟩ := ih (cut K g) (x+f a) hh
    have hb' : f b i = 0 := hb.2
    have hx : wt ((x+f a+f b) i) = 1 := by simp [he,hb',wt]
    have := cut_loss K g
    refine ⟨a+b,K.add_mem ha hb.1,?_⟩
    rw [map_add,← add_assoc,amount,sum_insert hi,hx]
    unfold amount at hw
    omega

def through (B : G) := (matrix B).vecMulLinear

theorem through_mul (B A : G) (x : Row d) :
    through A (through B x) = through (B*A) x := Matrix.vecMul_vecMul x (matrix B) (matrix A)

@[simp] theorem through_one (x : Row d) : through 1 x = x :=
  Matrix.vecMul_one x

theorem through_row (B A : G) (i : I) :
    through B (matrix A i) = matrix (A*B) i := rfl

theorem through_zero (B : G) (x : Row d) (a : I) (h : ∀ l ≤ a, x l = 0) :
    through B x a = 0 := by
  change ∑ l, x l * matrix B l a = 0
  apply sum_eq_zero
  intro l _
  rcases le_or_gt l a with hl|hl
  · rw [h l hl,zero_mul]
  rw [matrix_of_lt _ hl,mul_zero]

theorem through_inj (B : G) (x : Data (Ioc p c))
    (h : ∀ i ∈ Ioc p c, through B (embed _ x) i = 0) : x = 0 := by
  funext i
  have hi := mem_Ioc.mp i.property
  have he : through B⁻¹ (through B (embed _ x)) i = 0 := by
    apply through_zero
    intro l hl
    by_cases ha : p < l
    · exact h l (mem_Ioc.mpr ⟨ha,hl.trans hi.2⟩)
    exact through_zero B _ _ fun a ha' => embed_out _ (by simp; omega)
  rw [through_mul,mul_inv_cancel,through_one,embed_in x i.property] at he
  exact he

theorem boost (B : G) (K : Space (Data (Ioc p c))) (y : Row d) :
    ∃ x ∈ K, finrank F K ≤ amount (Ioc p c) (through B (y + embed _ x)) := by
  obtain ⟨x,hx,he⟩ := information (Ioc p c) K (through B y) ((through B).comp (embed _))
    (fun z _ hz => through_inj B z hz)
  exact ⟨_,hx,by rw [map_add]; exact he⟩

theorem triple_weight (T : Finset I) (x y : Row d) :
    2*amount T x ≤ amount T x + amount T y + amount T (x+y) ∧
    2*amount T y ≤ amount T x + amount T y + amount T (x+y) := by
  have hh : ∀ a b : F, 2*wt a ≤ wt a+wt b+wt (a+b) ∧ 2*wt b ≤ wt a+wt b+wt (a+b) := by decide
  unfold amount
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply]
  exact ⟨sum_le_sum (fun _ _ => (hh _ _).1),sum_le_sum (fun _ _ => (hh _ _).2)⟩


theorem expansion (B : G) (T : Finset I) (x : Data T) (a : I) :
    through B (embed T x) a = ∑ t : T, x t * matrix B t a := by
  change ∑ l, embed T x l * matrix B l a = _
  simpa only [mul_comm] using expand x (fun l => matrix B l a)

def shifts (g : G) (p c j : I) :=
  cut (LinearMap.ker (cross g (Ioc p c) (Ioo c j)).vecMulLinear)
    ((LinearMap.proj j).comp ((through g⁻¹).comp (embed (Ioc p c))))

theorem shifts_size (g : G) (p c j : I) :
    c.val-p.val ≤ (cross g (Ioc p c) (Ioo c j)).rank + finrank F (shifts g p c j) + 1 := by
  have hh := row_nullity g (Ioc p c) (Ioo c j)
  rw [Fin.card_Ioc] at hh
  have hh' := cut_loss (LinearMap.ker (cross g (Ioc p c) (Ioo c j)).vecMulLinear)
    ((LinearMap.proj j).comp ((through g⁻¹).comp (embed (Ioc p c))))
  unfold shifts
  omega

theorem shifts_zero {g : G} {x : Data (Ioc p c)} (h : x ∈ shifts g p c j)
    (l : I) (hl : l ∈ Ioc c j) : through g⁻¹ (embed _ x) l = 0 := by
  by_cases he : l = j
  · subst l; exact h.2
  have ha : l ∈ Ioo c j := by simp at hl ⊢; omega
  rw [expansion]
  exact congrFun (LinearMap.mem_ker.mp h.1) ⟨l,ha⟩


end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
