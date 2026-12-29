module

public import FixedModulusDiameter.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Finset

set_option autoImplicit false

namespace Paired

variable {d m : ℕ}

/-- Provisional and correction factors for paired deletion. Working with units allows the
same calculation over all composite moduli. -/
def provisional (a : Fin (d+1) → (ZMod m)ˣ) : SquareMatrix d m :=
  Matrix.of fun j i => if j ≤ i then (a j : ZMod m) * (↑((a i)⁻¹) : ZMod m) else 0

def correction (a : Fin (d+1) → (ZMod m)ˣ) (v : Fin (d+1) → ZMod m) : SquareMatrix d m :=
  Matrix.of fun j i => (if j = i then 1 else 0) +
    if j.val + 1 = i.val then (v j - (a j : ZMod m)) * (↑((a i)⁻¹) : ZMod m) else 0

variable (a : Fin (d+1) → (ZMod m)ˣ) (v r : Fin (d+1) → ZMod m)

theorem entry (j i : Fin (d+1)) :
    (correction a v * provisional a) j i =
      if j < i then v j * (↑((a i)⁻¹) : ZMod m) else if j = i then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [correction,provisional,Matrix.of_apply,add_mul,ite_mul,zero_mul,one_mul,
    sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  by_cases h : j < i
  · let k : Fin (d+1) := ⟨j.val+1,by omega⟩
    rw [sum_eq_single k]
    · simp [k,h,h.le]
      have he : (⟨j.val+1,by omega⟩ : Fin (d+1)) ≤ i := h
      rw [ite_eq_left he,← mul_assoc, mul_assoc (v j - _),Units.inv_mul,mul_one]
      ring
    · intro l _ hl
      rw [ite_eq_right (show j.val+1 ≠ l.val by simp [k,Fin.ext_iff] at hl; omega)]
    simp
  have he : ∀ l : Fin (d+1), j.val+1 = l.val → ¬l ≤ i := by intros; omega
  rw [sum_eq_zero (by
    intro l _
    split
    · rename_i hl
      rw [ite_eq_right (he l hl),mul_zero]
    rfl)]
  by_cases hj : j = i
  · subst j; simp
  simp [h,hj,show ¬j ≤ i by omega]

/-- Multiplication of an arbitrary tracked row by the two factors. -/
theorem row (i : Fin (d+1)) :
    (Matrix.vecMul r (correction a v * provisional a)) i =
      r i + (∑ j ∈ Iio i, r j * v j) * (↑((a i)⁻¹) : ZMod m) := by
  simp only [Matrix.vecMul,dotProduct,entry,mul_ite,mul_one,mul_zero]
  have h (j : Fin (d+1)) : (if j < i then r j * (v j * (↑((a i)⁻¹) : ZMod m)) else if j = i then r j else 0) =
      (if j < i then r j * v j * (↑((a i)⁻¹) : ZMod m) else 0) + (if j = i then r j else 0) := by
    split_ifs <;> first | omega | ring
  simp_rw [h]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← sum_filter,← sum_mul,add_comm]
  congr 3
  ext
  simp

/-- Express the updated row using suffix sums after solving for the pivot coefficient. -/
theorem phase (i : Fin (d+1)) (h : ∑ j, r j * v j = 0) :
    (Matrix.vecMul r (correction a v * provisional a)) i =
      r i + (-(∑ j ∈ Ici i, r j * v j)) * (↑((a i)⁻¹) : ZMod m) := by
  rw [row]
  have he : ∑ j ∈ Iio i, r j * v j = -(∑ j ∈ Ici i, r j * v j) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← sum_union (by exact disjoint_left.mpr fun j hj hj' =>
      (mem_Iio.mp hj).not_ge (mem_Ici.mp hj')),← h]
    congr 1
    ext j
    simp [lt_or_ge]
  rw [he]

end Paired

end UnitriangularModularDiameter.FixedModulus
