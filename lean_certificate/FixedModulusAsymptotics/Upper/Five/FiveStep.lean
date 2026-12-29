module

public import FixedModulusAsymptotics.Upper.Five.Five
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


namespace Five

open Track

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 5
local notation "M" => (1 : SquareMatrix d 5)

/-- The provisional value is exactly v. The correction part of
the column word is therefore empty. The parameter a is the inverse
of the next provisional value. -/
theorem grow (g V : G) (p : I) (e : Fin d) (Y x : I → R) (a v : R) (n : ℕ)
    (hp : p < e.castSucc) (hv : v ≠ 0)
    (st : Stage g p e.castSucc (inc g e Y v) v⁻¹ V x n) :
    ∃ B, Stage g p e.succ Y a B x (n+mag (v*a)) ∧
      (∀ j, j < e.succ → C (g*B) j = C (g*V) j) ∧
      x e.castSucc = Y e.castSucc + v := by
  obtain ⟨B,hc,ht,ho,hw,_⟩ := push g V e 0 (v*a) st.cost st.tail
  have he : e.succ.val = e.castSucc.val + 1 := rfl
  have hlt : e.castSucc < e.succ := by omega
  have hx (l : I) (hl : e.succ ≤ l) : x l = Y l := by
    rw [st.post l (hlt.le.trans hl),inc,matrix_of_lt g (hlt.trans_le hl),mul_zero,add_zero]
  have pivot (l : I) : matrix (g*B) l e.succ = matrix g l e.succ + a*(x l - Y l) := by
    rw [hw,st.pivot,inc]
    have eq (z : R) : v*a*(v⁻¹*z) = a*z := by
      rw [mul_comm v a,← mul_assoc, mul_assoc a, mul_inv_cancel₀ hv,mul_one]
    rw [mul_add (v*a),eq]; ring
  refine ⟨B,⟨by simpa only [show mag (0:R) = 0 by decide,Nat.add_zero] using hc,
    ht,st.pre,hx,?_,pivot⟩,ho,?_⟩
  · intro l hl hh hy
    have old := st.same _ hl hh (by
      simp [inc,hh,hy,Matrix.one_apply_ne (hl.trans_lt hp).ne])
    funext j
    rcases lt_trichotomy j e.succ with hj|rfl|hj
    · exact (congrFun (ho j hj) l).trans (congrFun old _)
    · rw [pivot,st.pre _ hl,hy,sub_zero,mul_zero,add_zero,hh]
    have h := cancel _ _ (ht j hj) g
    exact (congrFun h l).trans (congrFun hh _)
  rw [st.post _ le_rfl,inc,matrix_diagonal,mul_one]

/-- Repair the projected row by adjacent differences, from right to
left. At an invisible site use the same difference even if the whole
suffix is invisible. This preserves a zero on every tracked row. -/
structure Repair (g : G) (p i q j : I) (V W : G) (n : ℕ) : Prop where
  cost : Cost W n
  tail : Tail j.val W
  top : Tail (q.val-1) W
  fixed : Fixed p.val W
  row : ∀ l : I, p.val+1 < l.val → l ≤ j → l < q → matrix (g*V*W) i l = 0
  safe : ∀ l : I, p.val+1 < l.val → l ≤ j → l < q → matrix g i l = 0 →
    ∀ a ≤ p, matrix (g*V*W) a l = matrix g a l

theorem repair (g V B W : G) (p i q : I) (e : Fin d) (Y x : I → R) (a v : R) (n t : ℕ)
    (hi : i ≤ p) (hp : p < e.castSucc) (hq : e.succ ≤ q) (hv : v ≠ 0)
    (hy : Y i = 0 → matrix g i e.succ = 0)
    (hs : Stage g p e.castSucc (inc g e Y v) v⁻¹ V x n)
    (hs' : Stage g p e.succ Y a B x (n+mag (v*a)))
    (ho : ∀ j, j < e.succ → C (g*B) j = C (g*V) j)
    (hr : Repair g p i q e.castSucc V W t) :
    ∃ D, Repair g p i q e.succ B D (mag (corr (Y i) a (matrix g i e.succ) v)+t) := by
  let c := corr (Y i) a (matrix g i e.succ) v
  let z := if e.succ < q then c else 0
  obtain ⟨b,hb,hb'⟩ := signed z
  have he : e.succ.val = e.castSucc.val + 1 := rfl
  have hl : e.castSucc < e.succ := by omega
  have hle : p.val < e.val := hp
  have ht : Tail (q.val-1) (X (m := 5) e b) := by
    by_cases h : e.succ < q
    · exact tailX e b (by simp [Fin.lt_def] at h; omega)
    have hh : b = 0 := by rw [show z = 0 from ite_eq_right h] at hb'; simpa [mag] using hb'
    subst b
    simpa [X] using (Tail.one (d := d) (m := 5) (q := q.val-1))
  have before (l : I) (h : l < e.succ) :
      C (g*B*(X e b*W)) l = C (g*V*W) l := by
    rw [← mul_assoc]
    funext a
    change (matrix (g*B*X e b) * matrix W : SquareMatrix d 5) a l = (matrix (g*V) * matrix W : SquareMatrix d 5) a l
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rcases lt_or_ge k e.succ with hk|hk
    · rw [other _ _ _ _ _ hk.ne,show matrix (g*B) a k = matrix (g*V) a k from congrFun (ho k hk) a]
    rw [matrix_of_lt W (h.trans_le hk),mul_zero,mul_zero]
  have at_j (u : I) (hu : u ≤ p) (h : e.succ < q) :
      matrix (g*B*(X e b*W)) u e.succ =
        matrix g u e.succ - a*Y u + c * (-(v⁻¹*Y u)) := by
    have hc : matrix (g*B) u e.castSucc = -(v⁻¹*Y u) := by
      rw [show matrix (g*B) u e.castSucc = matrix (g*V) u e.castSucc from congrFun (ho _ hl) u,
        hs.pivot,hs.pre _ hu,inc]
      have eq : v⁻¹ * (v * matrix g u e.castSucc) = matrix g u e.castSucc :=
        inv_mul_cancel_left₀ hv _
      rw [zero_sub,mul_neg,mul_add,eq]; ring
    rw [← mul_assoc,show matrix (g*B*X e b*W) u e.succ = matrix (g*B*X e b) u e.succ from
      congrFun (cancel _ _ (hr.tail _ hl) _) u,col,hb,show z = c from ite_eq_left h,
      hc,hs'.pivot,hs'.pre _ hu]
    ring
  refine ⟨X e b*W,((costX e b).mul hr.cost).weaken ?_,
    (tailX e b (by simp)).mul (hr.tail.mono hl.le),ht.mul hr.top,
    (fixedX _ e hle.le b).mul hr.fixed,?_,?_⟩
  · rw [hb']
    unfold z c
    split <;> simp [mag]
  · intro l hp' hj hq'
    rcases eq_or_lt_of_le hj with rfl|h
    · rw [at_j _ hi hq']; exact (correction _ _ _ _ hv hy).1
    exact (congrFun (before _ h) i).trans (hr.row l hp' (by omega) hq')
  intro l hp' hj hq' hr' u hu
  rcases eq_or_lt_of_le hj with rfl|h
  · rw [at_j _ hu hq',show c = -(a*v) from (correction _ _ _ _ hv hy).2.1 hr']
    have hv' : a*v*(v⁻¹*Y u) = a*Y u := by rw [← mul_assoc,mul_assoc a, mul_inv_cancel₀ hv,mul_one]
    rw [neg_mul_neg,hv']; ring
  exact (congrFun (before _ h) u).trans (hr.safe l hp' (by omega) hq' hr' u hu)

end Five

end Sweep

end UnitriangularModularDiameter.FixedModulus
