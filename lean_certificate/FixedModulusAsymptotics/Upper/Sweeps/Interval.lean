module

public import FixedModulusAsymptotics.Upper.Schedules.Paths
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

def C (g : G) (j : I) := fun i => matrix g i j

def Tail (q : ℕ) (g : G) := ∀ j : I, q < j.val → C g j = C 1 j

variable {q : ℕ} {g h : Unitriangular d m}

theorem cancel (g : G) (j : I) (he : C g j = C 1 j) (h : G) : C (h*g) j = C h j := by
  funext i
  have hh : matrix (h*1) i j = matrix h i j := by simp
  refine Eq.trans ?_ hh
  change (matrix h * matrix g) i j = (matrix h * matrix (1 : G)) i j
  simp only [Matrix.mul_apply,show ∀ l, matrix g l j = matrix (1 : G) l j from congrFun he]

theorem Tail.one : Tail q (1 : G) := fun _ _ => rfl

theorem Tail.mul (hg : Tail q g) (hh : Tail q h) : Tail q (g*h) :=
  fun j hj => (cancel h j (hh j hj) g).trans (hg _ hj)

theorem Tail.inv (hg : Tail q g) : Tail q g⁻¹ := by
  intro j hj
  simpa using (cancel g j (hg j hj) g⁻¹).symm

theorem tailX (e : Fin d) (z : ℤ) (he : e.val < q) : Tail q (X (m := m) e z) := by
  intro j hj
  funext i
  simpa [C] using other (1 : G) e z i j (by simp [Fin.ext_iff]; omega)

end Sweep

namespace Paths

open Binary Sweep

variable {d m : ℕ} {r : Fin d} {g : Unitriangular d m} {i n l q : ℕ}
  {S : List ℕ} {u : ZMod m} {v : Fin (d+1) → ZMod m}

theorem Plan.bounded (h : Plan r v u i g S n) :
    ∃ V : Unitriangular d m, Cost V n ∧ Fixed r.val V ∧ Tail i V ∧
      ∀ j : Fin (d+1), j.val ≤ i → matrix (g * V) r.castSucc j = v j := by
  induction h with
  | done hh => exact ⟨1,trivialCost,fixedOne _,.one,by simpa using hh⟩
  | visit _ _ _ _ ih => exact ih
  | move e z hr he _ ih =>
    obtain ⟨V,hc,hf,ht,hv⟩ := ih
    exact ⟨X e z * V,(costX e z).mul hc,(fixedX _ _ hr _).mul hf,(tailX _ _ he).mul ht,by simpa [mul_assoc] using hv⟩

theorem Chain.partialRow {xs : List (ZMod m)} (h : Chain m u S xs n)
    (hu : IsUnit u) (hp : Plan r v u i 1 S l) (hr : r.val ≤ i)
    (hlen : i + xs.length = q) (hq : q ≤ d)
    (hxs : ∀ j : ℕ, ∀ hj : j < xs.length, ∀ k : Fin (d+1),
      k.val = i+1+j → xs[j] = v k) :
    ∃ V : Unitriangular d m, Cost V (l+n) ∧ Fixed r.val V ∧ Tail q V ∧ ∀ j : Fin (d+1), j.val ≤ q → matrix V r.castSucc j = v j := by
  induction h generalizing i l with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hlen
    subst q
    obtain ⟨V,hc,hf,ht,hv⟩ := hp.bounded
    refine ⟨V,by simpa using hc,hf,ht,?_⟩
    rw [one_mul] at hv
    exact hv
  | @cons S T a l' n xs hf _ ih =>
    rw [List.length_cons] at hlen
    let e : Fin d := ⟨i,by omega⟩
    have ha : a = v e.succ := hxs 0 (by simp) _ rfl
    have hz : matrix (1 : Unitriangular d m) r.castSucc e.succ = 0 :=
      Matrix.one_apply_ne (by simp [e,Fin.ext_iff]; omega)
    have ht := insert e hr hu hp (T := T) (l := l') (by rw [hz,mul_zero,← ha]; exact hf)
    rw [← Nat.add_assoc]
    refine ih ht (by simp [e]; omega) (by simp [e]; omega) ?_
    intro j hj k hk
    exact hxs (j+1) (by simp [hj]) k (by simp [e] at hk; omega)

theorem Chain.interval [NeZero m] {B : ℕ} (r : Fin d) (g : Unitriangular d m) (hr : r.val < q) (hq : q ≤ d)
    (hu : IsUnit u)
    (h : Chain m u [B] (List.ofFn fun j : Fin (q-r.val-1) =>
      matrix g r.castSucc ⟨r.val+2+j.val,by omega⟩) n) :
    ∃ V : Unitriangular d m, Cost V (2*m+n) ∧ Fixed r.val V ∧ Tail q V ∧
      ∀ j : Fin (d+1), j.val ≤ q → matrix V r.castSucc j = matrix g r.castSucc j := by
  obtain ⟨a',ha'⟩ := IsUnit.exists_right_inv hu
  let a := a' * (B : ZMod m)
  have ha : u*a = (B : ZMod m) := by rw [show a = a' * B from rfl,← mul_assoc,ha',one_mul]
  let b := matrix g r.castSucc r.succ - a
  let z : ℤ := a.val
  let w : ℤ := b.val
  have hz : (z : ZMod m) = a := by simp [z]
  have hw : (w : ZMod m) = b := by simp [w]
  have he : matrix ((1 : Unitriangular d m) * X r z) r.castSucc r.succ = a := by
    rw [col,matrix_diagonal,hz,mul_one]
    change (1 : SquareMatrix d m) r.castSucc r.succ + a = a
    rw [Matrix.one_apply_ne (by simp [Fin.ext_iff]),zero_add]
  have hp : Plan r (matrix g r.castSucc) u (r.val+1) 1 [B] (z.natAbs+(w.natAbs+0)) := by
    refine .move r z le_rfl (by omega) (.visit r.succ rfl (Or.inl ?_)
      (.move r w le_rfl (by omega) (.done ?_)))
    · rw [he,ha]
    intro j hj
    by_cases hj' : j = r.succ
    · subst j; rw [col,he,hw,matrix_diagonal,mul_one]; unfold b; ring
    rw [other _ _ _ _ _ hj',other _ _ _ _ _ hj']
    by_cases hh : j = r.castSucc
    · subst j; rw [matrix_diagonal,matrix_diagonal]
    have hlt : j < r.castSucc := by simp [Fin.ext_iff] at hj' hh; change j.val < r.val; omega
    rw [matrix_of_lt _ hlt,matrix_of_lt _ hlt]
  obtain ⟨V,hc,hf,ht,hv⟩ := h.partialRow hu hp (by omega) (by simp; omega) hq (by
    intro j hj k hk
    rw [List.getElem_ofFn]
    congr 1
    exact Fin.ext hk.symm)
  refine ⟨V,hc.weaken ?_,hf,ht,hv⟩
  simp only [z,w,Int.natAbs_natCast]
  have := a.val_lt
  have := b.val_lt
  omega

end Paths

end UnitriangularModularDiameter.FixedModulus
