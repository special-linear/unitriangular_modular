module

public import FixedModulusAsymptotics.Upper.Radix.StepMatrix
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


namespace Radix

open Paths


namespace Lift

open Binary

variable {m : ℕ}
local notation "Z" => ZMod m

variable {d : ℕ}


def corner (g : Unitriangular (d+1) m) : SquareMatrix d m :=
  (matrix g).submatrix Fin.succ Fin.succ

theorem corner_mul (g h : Unitriangular (d+1) m) :
    corner (g*h) = corner g * corner h := by
  ext i j
  change (matrix g * matrix h) i.succ j.succ = _
  rw [Matrix.mul_apply,Fin.sum_univ_succ,matrix_of_lt g (Fin.succ_pos i),
    zero_mul,zero_add,Matrix.mul_apply]
  rfl

theorem corner_one : corner (1 : Unitriangular (d+1) m) = 1 := by
  ext i j
  change (1 : SquareMatrix (d+1) m) i.succ j.succ = _
  simp [Matrix.one_apply]

def smaller (g : Unitriangular (d+1) m) : Unitriangular d m :=
  ⟨⟨corner g,corner g⁻¹, by rw [← corner_mul,mul_inv_cancel,corner_one],
    by rw [← corner_mul,inv_mul_cancel,corner_one]⟩,
   (mem_unitriangularSubgroup_iff _).mpr
    ⟨fun _ _ h => matrix_of_lt g (Fin.succ_lt_succ_iff.mpr h),fun _ => matrix_diagonal g _⟩⟩

theorem corner_X (i : Fin d) (z : ℤ) :
    corner (X (m := m) i.succ z) = matrix (X i z) := by
  ext j k
  change matrix (X (m := m) i.succ z) j.succ k.succ = _
  have aux {a : ℕ} (u : Fin a) (v w : Fin (a+1)) :
      matrix (X (m := m) u z) v w = (1:SquareMatrix a m) v w +
        (if w = u.succ then (z:Z)*(1:SquareMatrix a m) v u.castSucc else 0) := by
    conv_lhs => rw [← one_mul (X u z)]
    split
    next he => subst w; rw [col]; rfl
    next he => rw [other _ _ _ _ _ he,add_zero]; rfl
  rw [aux,aux,← Fin.succ_castSucc]
  simp [Matrix.one_apply]

theorem pad (w : Word d) :
    ∃ V : Unitriangular (d+1) m, Fixed 1 V ∧ Cost V w.length ∧
      corner V = matrix (w.eval m) := by
  induction w with
  | nil => exact ⟨1,fixedOne _,trivialCost,corner_one⟩
  | cons a w ih =>
    obtain ⟨V,hv,hc,he⟩ := ih
    have hu : (a.2:ℤ).natAbs = 1 := by rcases Int.units_eq_one_or a.2 with h|h <;> simp [h]
    rw [List.length_cons,add_comm w.length]
    refine ⟨_,(fixedX 1 a.1.succ (by simp) a.2).mul hv,by simpa only [hu] using (costX a.1.succ a.2).mul hc,?_⟩
    rw [corner_mul,corner_X,he]
    rfl

theorem project [NeZero m] (g : Unitriangular (d+1) m)
    (hg : matrix g 0 = (1:SquareMatrix (d+1) m) 0) :
    Cost g (diameter d m).toNat := by
  have hc := heightSubgroup_card (d := d) (m := m) 1 (NeZero.pos m)
  rw [heightSubgroup_one, Nat.card_congr Subgroup.topEquiv.toEquiv] at hc
  let : Finite (Unitriangular d m) := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Unitriangular d m) by rw [hc]; exact pow_pos (NeZero.pos _) _)).2
  let := Fintype.ofFinite (Unitriangular d m)
  have hfin : diameter d m ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp cayleyGraph_connected
  obtain ⟨w, hw, hl⟩ := (edist_le_iff_exists_word (smaller g) (diameter d m).toNat).mp
    (SimpleGraph.edist_le_ediam.trans (ENat.natCast_toNat hfin).symm.le)
  obtain ⟨V,hv,hn,he⟩ := pad (m := m) w
  rw [hw] at he
  have eq : V = g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    change matrix V i j = matrix g i j
    cases i using Fin.cases with
    | zero => rw [hv 0 (by simp),hg]
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [matrix_of_lt _ (Fin.succ_pos _),matrix_of_lt _ (Fin.succ_pos _)]
      | succ j => exact congrArg (fun A : SquareMatrix d m => A i j) he
  rw [← eq]; exact hn.weaken hl


theorem recurrence [NeZero m] {r : ℝ} (hr : 0 ≤ r) (h : LineCost m r) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, D n m ≤ D (n-1) m + r*n + K := by
  obtain ⟨K,hK⟩ := construct h
  refine ⟨max K 0,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  let L := r * (↑(d+2:ℕ):ℝ) + max K 0
  have hp : 0 ≤ L := by unfold L; positivity
  have hf : diameter (d+1) m ≤ (((diameter d m).toNat + ⌊L⌋₊ : ℕ) : ℕ∞) := by
    apply SimpleGraph.ediam_le_iff.mpr
    intro x y
    let g := x⁻¹*y
    obtain ⟨l,V,hv,he,hl⟩ := hK (d+1) g
    have hc := (project (g * V⁻¹) (row_cancel _ he.symm)).mul hv
    rw [inv_mul_cancel_right] at hc
    have hh : l ≤ ⌊L⌋₊ := Nat.le_floor (hl.trans
      (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hr)
        (le_max_left _ _)))
    simpa [g] using (hc.weaken (Nat.add_le_add_left hh _)) x
  have hb : ((diameter (d+1) m).toNat : ℝ) ≤ ((diameter d m).toNat:ℝ) + (⌊L⌋₊:ℝ) :=
    by exact_mod_cast ENat.toNat_le_of_le_natCast hf
  unfold D
  simp only [Nat.succ_sub_one]
  rw [add_assoc]
  exact hb.trans (add_le_add_right (Nat.floor_le hp) _)


end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
