module

public import FixedModulusAsymptotics.Upper.Binary.BinaryGain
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


open Track Paths

theorem unit_flow (a : F) : Flow 2 [1] [1] 0 a (2-wt a) := by
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) a with rfl|rfl
  · exact .tap (z := 1) (.inl rfl) (.mark (.inl (by decide)) (.tap (z := 1)
      (.inl rfl) (by rw [show (0:F)+1+1 = 0 by decide]; exact .skip .stop)))
  exact .tap (z := 1) (.inl rfl) (by rw [zero_add]; exact .mark (.inl rfl) (.skip .stop))

theorem all_zero (n : ℕ) (u : ℕ) : Chain 2 1 [u] (List.replicate n 0) 0 := by
  induction n generalizing u with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (T := [0]) (l := 0) (by rw [mul_zero]; exact .mark (.inl rfl) (.skip .stop)) (ih 0)

theorem write_seg (p j : I) (x : Row d) (pay : I → ℕ)
    (hp : ∀ a ∈ Ioc p j, pay a ≤ 2 ∧ (pay a ≤ wt (x a) ∨ ∀ l ∈ Icc a j, x l = 0)) :
    ∃ n, Chain 2 1 [1] (seg p j x) n ∧ n + ∑ a ∈ Ioc p j, pay a ≤ 2*(j.val-p.val) := by
  by_cases hz : ∀ a ∈ Ioc p j, x a = 0
  · have hh := seg_eq (p := p) (j := j) (f := x) (g := fun _ => 0)
      (fun a ha hb => hz _ (mem_Ioc.mpr ⟨ha,hb⟩))
    rw [hh]
    refine ⟨0,by simpa [seg] using all_zero (j.val-p.val) 1,?_⟩
    rw [zero_add]
    exact (sum_le_sum (s := Ioc p j) fun a ha => (hp a ha).1).trans_eq
      (by simp [Fin.card_Ioc,mul_comm])
  push Not at hz
  obtain ⟨a,ha,hh⟩ := hz
  have ha' := mem_Ioc.mp ha
  obtain ⟨e,rfl⟩ : ∃ e : Fin d, e.castSucc = p := ⟨⟨p.val,by omega⟩,rfl⟩
  have eh : e.succ.val = e.castSucc.val + 1 := rfl
  have he : e.succ ≤ j := by omega
  have hs : Ioc e.castSucc j = insert e.succ (Ioc e.succ j) := by
    ext; simp; omega
  obtain ⟨n,hc,hn⟩ := write_seg e.succ j x pay (by
    intro b hb; exact hp b (by rw [hs]; exact mem_insert_of_mem hb))
  have hl := (hp e.succ (by rw [hs]; simp)).2.resolve_right
    (fun h => hh (h a (mem_Icc.mpr ⟨ha'.1,ha'.2⟩)))
  rw [seg_start e j he,hs,sum_insert (by simp)]
  refine ⟨_,.cons (by rw [one_mul]; exact unit_flow _) hc,?_⟩
  have : wt (x e.succ) ≤ 1 := by unfold wt; split <;> decide
  omega
termination_by j.val-p.val
decreasing_by subst p; simp_wf; have := Fin.val_succ e; omega

theorem write_short (x : Row d) (hp : p ≤ c) (hj : c ≤ j)
    (hx : ∀ l ∈ Ioc c j, x l = 0) :
    ∃ n, Chain 2 1 [1] (seg p j x) n ∧ n + amount (Ioc p c) x ≤ 2*(c.val-p.val) := by
  let pay (a : I) := if a ≤ c then wt (x a) else 2
  obtain ⟨n,hn,hc⟩ := write_seg p j x pay (by
    intro a ha
    unfold pay
    split
    · exact ⟨by unfold wt; split <;> decide,.inl le_rfl⟩
    exact ⟨le_rfl,.inr fun l hl => hx _ (by simp at hl ⊢; omega)⟩)
  have he : Ioc p j = Ioc p c ∪ Ioc c j := by ext; simp; omega
  rw [he,sum_union (by simp [Finset.disjoint_left]; intros; omega),
    sum_congr rfl (show ∀ a ∈ Ioc p c, pay a = wt (x a) from fun a ha =>
      ite_eq_left (mem_Ioc.mp ha).2),
    sum_congr rfl (show ∀ a ∈ Ioc c j, pay a = 2 from fun a ha =>
      ite_eq_right (mem_Ioc.mp ha).1.not_ge),sum_const,Fin.card_Ioc,smul_eq_mul] at hc
  exact ⟨_,hn,by unfold amount; omega⟩

theorem write_out (g : G) (y : Row d) (i p j : I) (hj : p < j) :
    ∃ n, Chain 2 1 [1] (win p j (out g j i y)) n ∧
      n + ∑ a ∈ Ioo p j, credit g j i y a ≤ 2*(j.val-p.val-1) := by
  let l : I := ⟨j.val-1,by omega⟩
  have he : l.val+1 = j.val := by simp [l]; omega
  have hi : Ioo p j = Ioc p l := by ext; simp; omega
  have hw : win p j (out g j i y) = seg p l (out g j i y) := by
    apply List.ext_getElem
    · simp; omega
    intro a _ _; simp [win,seg]
  rw [hi,hw,show j.val-p.val-1 = l.val-p.val by omega]
  apply write_seg
  intro a ha
  rw [credit_eq]
  split
  next h =>
    have h' : a < j := by simp at ha; omega
    have hh (t) (ht : t ∈ Icc a l) : out g j i y t = -matrix g i j := by
      have hz : ∑ r ∈ Ico t j, matrix g i r*y r = 0 := sum_eq_zero
        fun r hr => by rw [h r (by simp at hr ht ⊢; omega),zero_mul]
      rw [out,flux,h t (by simp at ht ⊢; omega),hz,add_zero,zero_sub]
    refine ⟨by decide,?_⟩
    by_cases hz : -matrix g i j = 0
    · exact .inr (fun t ht => (hh t ht).trans hz)
    exact .inl (by rw [hh a (mem_Icc.mpr ⟨le_rfl,(mem_Ioc.mp ha).2⟩),wt,ite_eq_right hz])
  exact ⟨by unfold wt; split <;> decide,.inl le_rfl⟩

end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
