module

public import FixedModulusAsymptotics.Upper.Radix.Assembly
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


def cells (g : Unitriangular d m) := List.ofFn (matrix g 0)

theorem read (g : Unitriangular d m) (j : Fin (d+1)) :
    matrix g 0 j = (cells g)[j.val]'(by rw [cells,List.length_ofFn]; exact j.isLt) := by
  simp only [cells,List.getElem_ofFn]

theorem tap_matrix (a b : Z) (z : ℤ) (u v : List Z) (g : Unitriangular d m)
    (hg : cells g = u ++ [a,b] ++ v) :
    ∃ V : Unitriangular d m, Cost V z.natAbs ∧
      cells (g * V) = u ++ [a,b+z*a] ++ v := by
  have hd : d+1 = u.length+2+v.length := by have := congrArg List.length hg; simp [cells] at this; omega
  let i : Fin d := ⟨u.length, by omega⟩
  have ha : matrix g 0 i.castSucc = a := by
    rw [read]
    simp only [i,Fin.val_castSucc]
    simp [hg,List.append_assoc]
  have hb : matrix g 0 i.succ = b := by
    rw [read]
    simp only [i,Fin.val_succ]
    simp [hg,List.append_assoc,List.getElem_append_right]
  refine ⟨X i z,costX _ _,?_⟩
  apply List.ext_getElem (by simp [cells,hd]; omega)
  intro j hj hj'
  have hjd : j < d+1 := by simpa [cells] using hj
  let k : Fin (d+1) := ⟨j,hjd⟩
  change (cells _)[k.val] = _
  rw [← read]
  by_cases h : j = u.length+1
  · subst j
    rw [show k = i.succ by rfl,col,ha,hb]
    simp [List.append_assoc,List.getElem_append_right]
  rw [other _ _ _ _ _ (by simp [Fin.ext_iff,i,k,h]),read]
  simp only [k,hg,List.append_assoc,List.cons_append,List.nil_append]
  by_cases h' : j < u.length
  · simp [List.getElem_append_left h']
  simp only [List.getElem_append_right (Nat.le_of_not_gt h')]
  by_cases he : j = u.length
  · subst j; simp
  obtain ⟨l,hl⟩ : ∃ l, j-u.length = l+1+1 := ⟨j-u.length-2,by omega⟩
  simp only [hl,List.getElem_cons_succ]

theorem Steps.matrix_cost {xs ys : List (ZMod m)} {n : ℕ} (h : Steps xs ys n)
    (u v : List Z) (g : Unitriangular d m) (hg : cells g = u ++ xs ++ v) :
    ∃ V : Unitriangular d m, Cost V n ∧ cells (g * V) = u ++ ys ++ v := by
  induction h generalizing g u v with
  | refl => exact ⟨1,trivialCost,by simpa using hg⟩
  | tap => exact tap_matrix _ _ _ u v g hg
  | @append xs ys us vs n k _ _ ih ih' =>
    obtain ⟨A,ha,he⟩ := ih u (us++v) g (by simpa [List.append_assoc] using hg)
    obtain ⟨B,hb,hf⟩ := ih' (u++ys) v (g*A) (by simpa [List.append_assoc] using he)
    exact ⟨_,ha.mul hb,by simpa [mul_assoc,List.append_assoc] using hf⟩
  | trans _ _ ih ih' =>
    obtain ⟨A,ha,he⟩ := ih u v g hg
    obtain ⟨B,hb,hf⟩ := ih' u v (g*A) he
    exact ⟨_,ha.mul hb,by rwa [← mul_assoc]⟩
  | weaken _ hn ih =>
    obtain ⟨A,ha,he⟩ := ih u v g hg
    exact ⟨_,ha.weaken hn,he⟩

theorem construct {r : ℝ} (h : LineCost m r) :
    ∃ K : ℝ, ∀ (d : ℕ) (g : Unitriangular d m), ∃ n : ℕ, ∃ V : Unitriangular d m,
      Cost V n ∧ matrix V 0 = matrix g 0 ∧ (n:ℝ) ≤ r*d+K := by
  obtain ⟨K,_,hk⟩ := h
  refine ⟨K,fun d g => ?_⟩
  obtain ⟨n,hs,hn⟩ := hk (List.ofFn fun i : Fin d => matrix g 0 i.succ)
  rw [List.length_ofFn] at hs hn
  have he : cells (1 : Unitriangular d m) = 1::List.replicate d 0 := by
    rw [cells,List.ofFn_succ,matrix_diagonal]
    congr 1
    have hh : (fun i : Fin d => matrix (1 : Unitriangular d m) 0 i.succ) =
        fun _ => 0 := funext fun i => Matrix.one_apply_ne (by simp [Fin.ext_iff])
    rw [hh,List.ofFn_const]
  obtain ⟨V,hv,hc⟩ := hs.matrix_cost [] [] 1 (by simpa using he)
  simp only [List.append_nil,List.nil_append,one_mul] at hc
  refine ⟨_,_,hv,?_,hn⟩
  have hh : cells V = cells g := by rw [hc,cells,List.ofFn_succ,matrix_diagonal]
  exact List.ofFn_injective hh

end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
