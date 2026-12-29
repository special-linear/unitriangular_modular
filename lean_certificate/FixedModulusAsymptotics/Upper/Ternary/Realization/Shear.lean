module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Wipe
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


theorem span_get (h : z ∈ span x) :
    ∃ c : Fin x.length → R, ∑ i, c i • x.get i = z := by
  have he : {v | v ∈ x} = Set.range x.get := by
    ext v; exact List.mem_iff_get
  unfold span at h
  rw [he] at h
  exact (Submodule.mem_span_range_iff_exists_fun R).mp h

theorem subtract_prior {u : Fin (d+1)} (_hs : p < u) (hu : u ≤ j)
    (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val)
    (idx : Fin x.length → I) (hi : ∀ i, p < idx i ∧ idx i < u ∧ u.val ≤ (idx i).val+L)
    (hx : ∀ i, top g p (idx i) = x.get i) (c : Fin x.length → R)
    (S : Finset (Fin x.length)) :
    ∃ H, Fixed a H ∧ Tail j.val H ∧ Reach g H (S.card*budget 3 L) ∧
      top H p u = top g p u - ∑ i ∈ S, c i • x.get i ∧
      ∀ l, l ≠ u → top H p l = top g p l := by
  induction S using Finset.induction_on with
  | empty => exact ⟨g,hg,ht,by simp [Reach],by simp,fun _ _ => rfl⟩
  | @insert i S hn ih =>
    obtain ⟨A,hA,hT,hc,he,ho⟩ := ih
    obtain ⟨hp,hl,hk⟩ := hi i
    let V : G := rootElement ⟨(idx i,u),hl⟩ (-c i)
    have hV : Cost V (budget 3 L) := jump _ _ hl _ _ hk
    have hu' : C (A*V) u = C A u + (-c i) • C A (idx i) := by
      funext l
      change (matrix A * Matrix.transvection (idx i) u (-c i)) l u =
        matrix A l u + (-c i)*matrix A l (idx i)
      rw [Matrix.mul_transvection_apply_same]
    have hn' (b : I) (hb : b ≠ u) : C (A*V) b = C A b :=
      funext fun l => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    rw [card_insert_of_notMem hn,Nat.succ_mul]
    refine ⟨A*V,?_,hT.mul (tail_jump _ _ _ _ hu),hc.trans ?_,?_,
      fun b hb => (congrArg (head p) (hn' b hb)).trans (ho b hb)⟩
    · intro l hl'
      funext b
      by_cases hb : b = u
      · subst b
        have h₁ : l ≠ idx i := by omega
        simpa [C,hA l hl',Matrix.one_apply_ne h₁] using congrFun hu' l
      exact (congrFun (hn' b hb) l).trans (congrFun (hA _ hl') b)
    · intro n h
      simpa using h.mul hV.inv
    unfold top
    rw [hu',map_add,map_smul,sum_insert hn]
    change top A p u + (-c i) • top A p (idx i) = _
    rw [he,ho _ hl.ne,hx,neg_smul]; unfold top; abel

theorem wipe_one (h : region g p j = (y++x)++(z::l)) (hz : z ∈ span x) (hL : x.length ≤ L)
    (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) :
    ∃ H, Fixed a H ∧ Tail j.val H ∧ Reach g H (L*budget 3 L) ∧
      region H p j = (y++x)++(0::l) := by
  have hn := congrArg List.length h
  simp [region] at hn
  let u : I := ⟨p.val+1+(y++x).length,by simp; omega⟩
  let idx (i : Fin x.length) : I := ⟨p.val+1+(y.length+i.val),by omega⟩
  have hu : p < u ∧ u ≤ j := by simp [u,Fin.lt_def,Fin.le_def]; omega
  have hx (i : Fin x.length) : p < idx i ∧ idx i < u ∧ u.val ≤ (idx i).val+L := by
    simp [idx,u,Fin.lt_def]; omega
  have he (i : Fin x.length) : top g p (idx i) = x.get i := by
    have hh := congrArg (fun l : List Col => l[y.length+i.val]?) h
    simp [region,seg,show y.length+i.val < j.val-p.val by omega,
      List.append_assoc,List.getElem?_append_right,show y.length ≤ y.length+i.val by omega,
      List.getElem?_append_left i.isLt] at hh
    exact hh
  have he' : top g p u = z := by
    have hh := congrArg (fun l : List Col => l[(y++x).length]?) h
    simp only [region,seg,List.getElem?_ofFn,dite_eq_left (show (y++x).length < j.val-p.val by simp; omega),
      List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hh
    exact hh
  obtain ⟨c,hc⟩ := span_get hz
  obtain ⟨H,hH,hT,hr,hu',ho⟩ := subtract_prior hu.1 hu.2 hg ht ha idx hx he c univ
  rw [hc,he',sub_self] at hu'
  refine ⟨_,hH,hT,hr.weaken (Nat.mul_le_mul_right _ (by simpa)),?_⟩
  apply List.ext_getElem
  · simp [region,hn]
  intro i hi hi'
  have hl : i < j.val-p.val := by simpa [region] using hi
  by_cases hh : i = (y++x).length
  · subst i
    rw [List.getElem_append_right le_rfl]
    simpa [region,seg,u] using hu'
  have heq : (region H p j)[i] = (region g p j)[i]'(by simpa [region] using hl) := by
    simp only [region,seg,List.getElem_ofFn]
    exact ho _ (by intro h; apply hh; have := congrArg Fin.val h; simp [u] at this ⊢; omega)
  rw [heq]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,h]
  by_cases he : i < (y++x).length
  · rw [List.getElem?_append_left he,List.getElem?_append_left he]
  have he : (y++x).length ≤ i := by omega
  rw [List.getElem?_append_right he,List.getElem?_append_right he]
  cases he' : i-(y++x).length with
  | zero => omega
  | succ i => rfl

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
