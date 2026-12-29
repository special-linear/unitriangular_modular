module

public import FixedModulusAsymptotics.Upper.Sweeps.Stage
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

variable {d m : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)
local notation "R" => ZMod m

open Paths

def Walk (xs : List R) (u n : ℕ) :=
  ∃ b : ℕ, ∀ l k, Chain m 1 [u] l k → Chain m 1 [b] (xs++l) (n+k)

theorem Walk.finish {xs : List (ZMod m)} {u n : ℕ} (h : Walk xs u n) :
    ∃ b, Chain m 1 [b] xs n := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,by simpa using hb [] 0 .nil⟩

theorem Walk.add {xs : List (ZMod m)} {u n v l : ℕ} {a : ZMod m}
    (h : Walk xs u n) (hf : Flow m [u] [v] 0 a l) : Walk (xs++[a]) v (n+l) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun ys k hy => ?_⟩
  rw [List.append_assoc,Nat.add_assoc]
  exact hb _ _ (.cons (by rwa [one_mul]) hy)

/-- Two candidate carriers for each of the two remaining sweeps.
The two costs can be minimized independently. -/
def Run (g : G) (p i j : I) (Y : I → R) (a c : R) (u w B : ℕ) : Prop :=
  ∃ V x n t t', Stage g p j Y a V x n ∧
    Walk (win p j (matrix (g*V) i)) u t ∧ Walk (win p j (matrix (g*V) i)) w t' ∧
    2*n + (win p j x |>.map (charge 1) |>.sum) +
      (win p j x |>.map (charge c) |>.sum) + t + t' ≤ B

variable [NeZero m]

theorem Run.init (g : G) (p i j : I) (k : ℕ) (hg : Head g p k) (hj : j.val = p.val+1)
    (a c : R) (Y : I → R) (hy : Clean g p Y) (u w : ℕ) :
    Run g p i j Y a c u w (2*(k*budget m k)) := by
  obtain ⟨V,x,h⟩ := start _ _ _ _ hg hj a Y hy
  have he (f : I → R) : win p j f = [] := List.length_eq_zero_iff.mp (by simp [hj])
  refine ⟨V,x,_,0,0,h,?_⟩
  simp only [he]
  have e (b : ℕ) : Walk ([] : List R) b 0 := ⟨b,fun l k h => by simpa⟩
  exact ⟨e u,e w,by simp⟩

variable {g : Unitriangular d m} {p i j : Fin (d+1)} {Y : Fin (d+1) → ZMod m}
  {a b c v : ZMod m} {e : Fin d} {u w u' w' l l' B : ℕ}

theorem Run.add (hi : i ≤ p) (hp : p < e.castSucc) (hb : b*b = 1)
    (h : Run g p i e.castSucc (inc g e Y v) b c u w B)
    (hr : Flow m [u] [u'] 0 (matrix g i e.castSucc - b*(Y i + v*matrix g i e.castSucc)) l)
    (hr' : Flow m [w] [w'] 0 (matrix g i e.castSucc - b*(Y i + v*matrix g i e.castSucc)) l')
    (a : R) :
    Run g p i e.succ Y a c u' w'
      (B + (2*fee b a v + charge 1 (Y e.castSucc + v) + charge c (Y e.castSucc + v) + l + l')) := by
  obtain ⟨V,x,n,t,t',hs,hu,hw,hh⟩ := h
  obtain ⟨W,hs',he,hx⟩ := extend hi hp hb hs a
  refine ⟨W,x,_,t+l,t'+l',hs',?_⟩
  rw [he,hx]
  exact ⟨hu.add hr,hw.add hr',by simp only [List.map_append,List.map_singleton,
    List.sum_append,List.sum_singleton]; omega⟩

omit [NeZero m] in
theorem Run.weaken {D : ℕ} (h : Run g p i j Y a c u w B) (hd : B ≤ D) :
    Run g p i j Y a c u w D := by
  obtain ⟨_,_,_,_,_,hs,hu,hw,hh⟩ := h
  exact ⟨_,_,_,_,_,hs,hu,hw,hh.trans hd⟩

omit [NeZero m] in
/-- Isolate the last column using a word realizing the prescribed image. -/
theorem Stage.close {x : Fin (d+1) → ZMod m} {n l : ℕ} {V U : Unitriangular d m}
    (hs : Stage g p j (C g j) 1 V x n) (hj : p < j) (ht : Tail j.val g)
    (hf : Fixed (p.val+1) U) (ht' : Tail j.val U) (hcu : Cost U l)
    (hcol : ∀ a, matrix U a j = M a j + if a < j then 1*x a else 0) :
    ∃ H : G, Tail (j.val-1) H ∧
      (∀ a ≤ p, matrix H a = matrix (g*V) a) ∧
      (∀ a ≤ p, matrix g a = M a → matrix H a = M a) ∧
      ∀ k, Cost H k → Cost g (k+(n+l)) := by
  let H := U⁻¹*(g*V)
  have he (l : I) (hl : l ≤ p) : matrix H l = matrix (g*V) l := by
    funext b
    change (matrix U⁻¹ * matrix (g*V)) l b = _
    rw [Matrix.mul_apply]
    simp [hf.inv l (by omega),Matrix.one_apply]
  have htH : Tail (j.val-1) H := by
    intro l hl
    by_cases hlj : j < l
    · exact (ht'.inv.mul (ht.mul hs.tail)) l hlj
    have e : l = j := by omega
    subst l
    have heq : C (g*V) j = C U j := by
      funext a
      unfold C
      rw [hs.pivot,hcol]
      by_cases hal : a < j
      · simp [hal,Matrix.one_apply_ne hal.ne,C]
      rw [ite_eq_right hal,hs.post a (le_of_not_gt hal),sub_self,mul_zero,add_zero,add_zero]
      rcases eq_or_lt_of_le (le_of_not_gt hal) with rfl|hl
      · rw [matrix_diagonal,Matrix.one_apply_eq]
      rw [matrix_of_lt _ hl,Matrix.one_apply_ne hl.ne.symm]
    have hmul : ∀ a, matrix (g*V) a j = matrix U a j := congrFun heq
    funext a
    change (matrix U⁻¹ * matrix (g*V)) a j = _
    have hu' : (matrix U⁻¹ * matrix U) a j = C 1 j a := by
      change matrix (U⁻¹*U) a j = _; rw [inv_mul_cancel]; rfl
    simpa only [Matrix.mul_apply,hmul] using hu'
  refine ⟨H,htH,he,?_,?_⟩
  · intro l hl hlg
    rw [he l hl,hs.same l hl hlg (by simp [C,hlg,Matrix.one_apply_ne (hl.trans_lt hj).ne])]
  intro k hk
  have he' := (hcu.mul hk).mul hs.cost.inv
  simp only [H,mul_inv_cancel_left,mul_inv_cancel_right] at he'
  apply he'.weaken
  omega

theorem Run.finish (hi : i ≤ p) (hj : p < j) (ht : Tail j.val g)
    (hc : c*c = 1) (h : Run g p i j (C g j) 1 c u w B) :
    ∃ (H : G) (n t b : ℕ), Tail (j.val-1) H ∧
      (∀ l ≤ p, matrix g l = M l → matrix H l = M l) ∧
      Chain m 1 [b] (win p j (matrix H i)) t ∧ 2*(n+t) ≤ B+4*m ∧
      ∀ l, Cost H l → Cost g (l+n) := by
  obtain ⟨V,x,n,t,t',hs,hu,hw,hh⟩ := h
  obtain ⟨z,hz,hz',_⟩ : ∃ z : R, z*z = 1 ∧
      2*((win p j x).map (charge z)).sum ≤ ((win p j x).map (charge 1)).sum +
        ((win p j x).map (charge c)).sum ∧ (z=1 ∨ z=c) := by
    rcases le_total ((win p j x).map (charge 1)).sum ((win p j x).map (charge c)).sum with h|h
    · exact ⟨1,by simp,by omega,.inl rfl⟩
    exact ⟨c,hc,by omega,.inr rfl⟩
  obtain ⟨U,hf,ht',hcu,hcol⟩ := column_word p j hj x hs.pre z 1 hz
  obtain ⟨H,htH,he,hsame,hclose⟩ := hs.close hj ht hf ht' hcu hcol
  obtain ⟨l,b,hb,hb'⟩ : ∃ l b, Chain m 1 [b] (win p j (matrix H i)) l ∧ 2*l ≤ t+t' := by
    rw [he i hi]
    rcases le_total t t' with h|h
    · obtain ⟨b,hb⟩ := hu.finish; exact ⟨_,b,hb,by omega⟩
    obtain ⟨b,hb⟩ := hw.finish; exact ⟨_,b,hb,by omega⟩
  refine ⟨H,n+(((win p j x).map (charge z)).sum+2*m),_,b,htH,hsame,hb,by omega,?_⟩
  intro k hk
  apply (hclose k hk).weaken
  split <;> omega

end Sweep

end UnitriangularModularDiameter.FixedModulus
