module

public import FixedModulusDiameter.Asymptotics
public import FixedModulusDiameter.Binary
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Realizing the P1 interface schedules as matrix words -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Paths

open Binary

variable {d m : ℕ}

def EitherSign (x y : ZMod m) : Prop := x = y ∨ x = -y

/-- A schedule for a single coordinate. Visits may be reused until skipped. -/
inductive Flow (m : ℕ) : List ℕ → List ℕ → ZMod m → ZMod m → ℕ → Prop
  | stop {S x} : Flow m S [] x x 0
  | skip {a S T x y n} : Flow m S T x y n → Flow m (a::S) T x y n
  | mark {a S T x y n} : EitherSign x (a : ℕ) → Flow m S T x y n → Flow m S (a::T) x y n
  | tap {a S T x y n z} : EitherSign (z : ZMod m) (a : ℕ) → Flow m (a::S) T (x+z) y n →
      Flow m (a::S) T x y (n+1)

/-- A word from g that matches the target through i, visiting the prescribed
magnitudes at i in the indicated order, using only edges from r to i. -/
inductive Plan (r : Fin d) (v : Fin (d+1) → ZMod m) (u : ZMod m) (i : ℕ) :
    Unitriangular d m → List ℕ → ℕ → Prop
  | done {g} : (∀ j : Fin (d+1), j.val ≤ i → matrix g r.castSucc j = v j) →
      Plan r v u i g [] 0
  | visit {g a S n} (j : Fin (d+1)) : j.val = i →
      EitherSign (u * matrix g r.castSucc j) (a : ℕ) → Plan r v u i g S n →
      Plan r v u i g (a::S) n
  | move {g S n} (e : Fin d) (z : ℤ) : r.val ≤ e.val → e.val < i →
      Plan r v u i (g * X e z) S n → Plan r v u i g S (z.natAbs + n)

variable {r : Fin d} {g g' : Unitriangular d m} {i : ℕ} {a n l : ℕ}
  {S T : List ℕ} {u : ZMod m} {v : Fin (d+1) → ZMod m}

theorem Plan.copy (h : Plan r v u i g S n)
    (he : ∀ j : Fin (d+1), j.val ≤ i → matrix g' r.castSucc j = matrix g r.castSucc j) :
    Plan r v u i g' S n := by
  induction h generalizing g' with
  | done hh => exact .done fun j hj => (he j hj).trans (hh j hj)
  | visit j hj hz _ ih => exact .visit j hj (by rw [he j hj.le]; exact hz) (ih he)
  | move e z hr hi _ ih =>
    refine .move e z hr hi (ih ?_)
    intro j hj
    by_cases h : j = e.succ
    · subst j
      rw [col,col,he _ hj,he _ hi.le]
    rw [other _ _ _ _ _ h, other _ _ _ _ _ h,he _ hj]

theorem Plan.weakenIndex (h : Plan r v u i g S n) (e : Fin d) (hi : e.val = i)
    (he : matrix g r.castSucc e.succ = v e.succ) :
    Plan r v u (i+1) g [] n := by
  induction h with
  | done hh =>
    apply Plan.done
    intro j hj
    by_cases h : j = e.succ
    · rw [h]; exact he
    exact hh j (by simp [Fin.ext_iff] at h; omega)
  | visit _ _ _ _ ih => exact ih he
  | move f z hr hf _ ih =>
    apply Plan.move f z hr (by omega)
    apply ih
    rw [other _ _ _ _ _ (by simp [Fin.ext_iff]; omega : e.succ ≠ f.succ)]
    exact he

private theorem unit_tap {x z : ZMod m} (hx : EitherSign (u*x) a)
    (hz : EitherSign z (a : ZMod m)) :
    ∃ b : ℤ, b.natAbs = 1 ∧ u * ((b : ZMod m)*x) = z := by
  rcases hx with hx | hx <;> rcases hz with rfl | rfl
  · exact ⟨1,rfl,by simpa using hx⟩
  · exact ⟨-1,rfl,by simp [hx]⟩
  · exact ⟨-1,rfl,by simp [hx]⟩
  · exact ⟨1,rfl,by simpa using hx⟩

/-- P1. Insert the taps at their input visits. The induction also allows the
new edge to have been used already, as recorded by its current value. -/
theorem insert (e : Fin d) (hr : r.val ≤ e.val) (hu : IsUnit u)
    (h : Plan r v u e.val g S n)
    (f : Flow m S T (u * matrix g r.castSucc e.succ) (u * v e.succ) l) :
    Plan r v u (e.val+1) g T (n+l) := by
  generalize he : u * matrix g r.castSucc e.succ = x at f
  generalize hy : u * v e.succ = y at f
  induction f generalizing g n with
  | stop =>
    rw [Nat.add_zero]
    exact h.weakenIndex e rfl (hu.mul_left_cancel (he.trans hy.symm))
  | mark hz _ ih => exact .visit e.succ rfl (by rw [he]; exact hz) (ih h he hy)
  | @skip a S T x y l _ ih =>
    generalize hs : a :: S = L at h
    induction h with
    | done => contradiction
    | visit j hj hz hp _ => cases hs; exact ih hp he hy
    | move j b hj hj' _ rec =>
      rw [Nat.add_assoc]
      exact .move j b hj (by omega) (rec (by rw [other _ _ _ _ _ (by simp [Fin.ext_iff]; omega),he]) hs)
  | @tap a S T x y l z hz _ ih =>
    generalize hs : a :: S = L at h
    induction h with
    | done => contradiction
    | @visit g b S' n j hj hw hp _ =>
      cases hs
      have hh : j = e.castSucc := Fin.ext hj
      subst j
      obtain ⟨b,hb,hz'⟩ := unit_tap hw hz
      have hw' : Plan r v u e.val (g * X e b) (a::S) n :=
        (Plan.visit e.castSucc rfl hw hp).copy fun j hj =>
          other _ _ _ _ _ (by simp [Fin.ext_iff]; omega)
      have hh : u * matrix (g * X e b) r.castSucc e.succ = x+z := by
        rw [col,mul_add,he,hz']
      rw [show n+(l+1) = b.natAbs+(n+l) by omega]
      exact .move e b hr (by omega) (ih hw' hh hy)
    | move j b hj hj' _ rec =>
      rw [Nat.add_assoc]
      exact .move j b hj (by omega) (rec (by rw [other _ _ _ _ _ (by simp [Fin.ext_iff]; omega),he]) hs)

theorem Plan.realize (h : Plan r v u i g S n) :
    ∃ V : Unitriangular d m, Cost V n ∧ Fixed r.val V ∧
      ∀ j : Fin (d+1), j.val ≤ i → matrix (g * V) r.castSucc j = v j := by
  induction h with
  | done hh => exact ⟨1,trivialCost,fixedOne _,by simpa using hh⟩
  | visit _ _ _ _ ih => exact ih
  | move e z hr _ _ ih =>
    obtain ⟨V,hc,hf,hv⟩ := ih
    exact ⟨X e z * V,(costX e z).mul hc,(fixedX _ _ hr _).mul hf,by simpa [mul_assoc] using hv⟩

/-- A chain of interfaces for the free coordinates to the right of the source. -/
inductive Chain (m : ℕ) (u : ZMod m) : List ℕ → List (ZMod m) → ℕ → Prop
  | nil {L} : Chain m u L [] 0
  | cons {S T a l n xs} : Flow m S T 0 (u*a) l → Chain m u T xs n →
      Chain m u S (a::xs) (l+n)

theorem Chain.extend {xs : List (ZMod m)} (h : Chain m u S xs n)
    (hu : IsUnit u) (hp : Plan r v u i 1 S l) (hr : r.val ≤ i)
    (hlen : i + xs.length = d)
    (hxs : ∀ j : ℕ, ∀ hj : j < xs.length, ∀ k : Fin (d+1),
      k.val = i+1+j → xs[j] = v k) :
    ∃ V : Unitriangular d m, Cost V (l+n) ∧ Fixed r.val V ∧ matrix V r.castSucc = v := by
  induction h generalizing i l with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hlen
    obtain ⟨V,hc,hf,hv⟩ := hp.realize
    refine ⟨V,by simpa using hc,hf,?_⟩
    rw [one_mul] at hv
    exact funext fun j => hv j (by omega)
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

theorem Chain.row [NeZero m] (r : Fin d) (g : Unitriangular d m)
    (hu : IsUnit u)
    (h : Chain m u [1] (List.ofFn fun j : Fin (d-r.val-1) =>
      matrix g r.castSucc ⟨r.val+2+j.val,by omega⟩) n) :
    ∃ V : Unitriangular d m, Cost V (2*m+n) ∧ Fixed r.val V ∧
      matrix V r.castSucc = matrix g r.castSucc := by
  obtain ⟨a,ha⟩ := IsUnit.exists_right_inv hu
  let b := matrix g r.castSucc r.succ - a
  let z : ℤ := a.val
  let w : ℤ := b.val
  have hz : (z : ZMod m) = a := by simp [z]
  have hw : (w : ZMod m) = b := by simp [w]
  have he : matrix ((1 : Unitriangular d m) * X r z) r.castSucc r.succ = a := by
    rw [col,matrix_diagonal,hz,mul_one]
    change (1 : SquareMatrix d m) r.castSucc r.succ + a = a
    rw [Matrix.one_apply_ne (by simp [Fin.ext_iff]),zero_add]
  have hp : Plan r (matrix g r.castSucc) u (r.val+1) 1 [1] (z.natAbs+(w.natAbs+0)) := by
    refine .move r z le_rfl (by omega) (.visit r.succ rfl (Or.inl ?_)
      (.move r w le_rfl (by omega) (.done ?_)))
    · rw [he,ha,Nat.cast_one]
    intro j hj
    by_cases hj' : j = r.succ
    · subst j; rw [col,he,hw,matrix_diagonal,mul_one]; unfold b; ring
    rw [other _ _ _ _ _ hj',other _ _ _ _ _ hj']
    by_cases hh : j = r.castSucc
    · subst j; rw [matrix_diagonal,matrix_diagonal]
    have hlt : j < r.castSucc := by simp [Fin.ext_iff] at hj' hh; change j.val < r.val; omega
    rw [matrix_of_lt _ hlt,matrix_of_lt _ hlt]
  obtain ⟨V,hc,hf,hv⟩ := h.extend hu hp (by omega) (by simp; omega) (by
    intro j hj k hk
    rw [List.getElem_ofFn]
    congr 1
    exact Fin.ext hk.symm)
  refine ⟨V,hc.weaken ?_,hf,hv⟩
  simp only [z,w,Int.natAbs_natCast]
  have := a.val_lt
  have := b.val_lt
  omega

end Paths

end UnitriangularModularDiameter.FixedModulus
