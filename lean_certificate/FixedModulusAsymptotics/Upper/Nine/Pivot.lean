module

public import FixedModulusAsymptotics.Upper.Nine.Prefix
public import FixedModulusAsymptotics.Upper.Nine.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Nine

open Paths Binary

set_option autoImplicit false


open Finset
open scoped commutatorElement

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 9
local notation "idM" => (1 : SquareMatrix d 9)


/-- If the row being eliminated agrees with the row at the reserved
boundary position on the tail, multiplication by the inverse leaves
only a single extra entry at that boundary. -/
private theorem match_row {g V : G} {i j : I}
    (hi : matrix V i = idM i)
    (he : matrix g i = idM i + matrix V j) :
    matrix (g*V⁻¹) i = idM i + idM j := by
  funext k
  rw [← hi] at he
  change (matrix g * matrix V⁻¹) i k = idM i k + idM j k
  have hh (r : I) : (matrix V * matrix V⁻¹) r k = idM r k := by
    change matrix (V * V⁻¹) r k = _
    rw [mul_inv_cancel]; rfl
  rw [← hh,← hh,Matrix.mul_apply,he,Matrix.mul_apply,Matrix.mul_apply]
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

def overhead (k : ℕ) := 3 * (k * budget k) + 18

/-- Keep one boundary position free while processing the other rows in
the block. Only the two operations on the prefix and the final correction
use nonadjacent roots. -/
theorem pivot (g : G) (r : Fin d) (k : ℕ) (s : Finset I) (hs : s.Nonempty)
    (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val ≤ i.val+k) (hk : s.card ≤ k) :
    ∃ i ∈ s, ∃ (g' : G) (n : ℕ),
      9*n*s.card ≤ (22*(d-r.val-1)+36)*s.card + 2916*(d-r.val-1) ∧
      matrix g' i = idM i ∧
      (∀ j, j < r.castSucc → j ≠ i → matrix g j = idM j → matrix g' j = idM j) ∧
      ∀ l, Cost g' l → Cost g (l + n + overhead k) := by
  let xs := List.ofFn fun b : Fin (d-r.val-1) =>
    fun i : I => matrix g i ⟨r.val+2+b.val,by omega⟩
  obtain ⟨i,hi,w,n,hw,hn⟩ := Nine.choose s hs xs
  simp only [xs,List.length_ofFn] at hn
  obtain ⟨hir,hk'⟩ := hsub i hi
  obtain ⟨A,ha,hA,hA'⟩ := combine g i w (s.filter (i < ·)) k (by
    intro j hj
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    exact ⟨hij,by have := (hsub _ hj).1; simp [Fin.lt_def] at this; omega⟩)
  let f := matrix (A*g) i
  obtain ⟨P,_,hP,_⟩ := adjust 1 r.castSucc f (Ioi r.castSucc) d
    (by intro j hj; exact ⟨mem_Ioi.mp hj,by omega⟩)
  rw [one_mul] at hP
  have hh : xs.map (mix s i w) = List.ofFn fun b : Fin (d-r.val-1) =>
      matrix P r.castSucc ⟨r.val+2+b.val,by omega⟩ := by
    unfold xs
    rw [List.map_ofFn]
    congr 1
    funext b
    rw [hP,ite_eq_left (by simp [Fin.lt_def]; omega)]
    exact (hA _).symm
  rw [hh] at hw
  obtain ⟨V,hv,hf,hrow⟩ := Chain.row r P isUnit_one hw
  let set := Ioc i r.castSucc
  have hset : ∀ j ∈ set, i < j ∧ j.val ≤ i.val+k := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_Ioc.mp hj
    exact ⟨hj,by simpa using (Fin.le_def.mp hj').trans hk'⟩
  have hsize : set.card ≤ k := by
    have := Finset.card_le_card_of_injOn (fun j : I => j.val-i.val-1)
      (s := set) (t := range k)
      (by intro j hj; obtain ⟨hl,hu⟩ := hset j hj; exact mem_range.mpr (by dsimp; omega))
      (by intro j hj l hl he; have := (hset j hj).1; have := (hset l hl).1
          dsimp at he; omega)
    simpa using this
  obtain ⟨B,hb,hB,hB'⟩ := adjust (A*g) i (idM i + matrix V r.castSucc) set k hset
  have he : matrix (A*g*B) i = idM i + matrix V r.castSucc := by
    funext j
    rw [hB]
    split
    · rfl
    rename_i hj
    simp only [set,mem_Ioc,not_and] at hj
    rcases lt_trichotomy j i with hl|rfl|hl
    · simp [matrix_of_lt _ hl,Matrix.one_apply_ne hl.ne.symm,matrix_of_lt V (hl.trans hir)]
    · simp [matrix_diagonal,matrix_of_lt V hir]
    have hj' := lt_of_not_ge (hj hl)
    rw [Pi.add_apply,Matrix.one_apply_ne hl.ne,zero_add,hrow,hP,
      ite_eq_left (mem_Ioi.mpr hj')]
  let H := A*g*B*V⁻¹
  have hh' : matrix H i = idM i + idM r.castSucc :=
    match_row (hf _ hir) he
  obtain ⟨C,hc,hC,hC'⟩ := adjust H i (idM i) set k hset
  refine ⟨i,hi,H*C,n,hn,?_,?_,?_⟩
  · funext j
    rw [hC]
    split
    · rfl
    rename_i hj
    have hne : r.castSucc ≠ j := by rintro rfl; exact hj (mem_Ioc.mpr ⟨hir,le_rfl⟩)
    rw [hh',Pi.add_apply,Matrix.one_apply_ne hne,add_zero]
  · intro j hj hji he
    apply hC' _ hji
    have ha' := hB' _ hji ((hA' _ hji).trans he)
    exact row_cancel _ (ha'.trans (hf _ hj).symm)
  intro l hl
  have h := ((((ha.inv.mul hl).mul hc.inv).mul hv).mul hb.inv)
  simp only [H,mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one] at h
  have hs' := (Finset.card_filter_le s (i < ·)).trans hk
  apply h.weaken
  unfold overhead
  have := Nat.mul_le_mul_right (budget k) hs'
  have := Nat.mul_le_mul_right (budget k) hsize
  omega

end UnitriangularModularDiameter.FixedModulus.Nine
