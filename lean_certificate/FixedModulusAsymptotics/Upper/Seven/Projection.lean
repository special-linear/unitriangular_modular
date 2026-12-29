module

public meta import FixedModulusAsymptotics.Upper.Seven.Field
public meta import FixedModulusAsymptotics.Upper.Seven.Seven
public meta import Mathlib.Algebra.Field.ZMod
public import FixedModulusAsymptotics.Upper.Seven.Field
public import FixedModulusAsymptotics.Upper.Seven.Seven
public import Mathlib.Algebra.Field.ZMod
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


namespace Field7

variable {α : Type} [Fintype α]

open Track
variable [DecidableEq α]

theorem pen_sum : ∀ a : R, ∑ t : R, pen (a+t) = 14 := by native_decide
theorem unit_sum : ∀ a : R, ∑ t : R, (if mag (a+t) = 1 then 1 else 0 : ℕ) = 2 := by native_decide
theorem nz_sum : ∀ a : R, ∑ t : R, Sparse.nz (a+t) = 6 := by native_decide
theorem same_sum : ∀ a b : R, ∑ t : R, same a (b+t) = 2*Sparse.nz a := by native_decide

def reward (w x y : Track.Vec 7 α) := 6*hit (dot w) x y + 7*matching (dot w) x y

/-- Each successive pair of nonzero tracked columns earns the same
average credit. A proportional pair is paid for by a reset, and an
independent pair by the saving from a repeated magnitude. -/
theorem edge {x y : Track.Vec 7 α} (hx : x ≠ 0) (hy : y ≠ 0) :
    12*Fintype.card (Track.Vec 7 α) ≤ 7 * ∑ w, reward w x y := by
  classical
  unfold reward
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  obtain ⟨u,hu⟩ := dual hx
  by_cases hp : y = dot u y • x
  · have eq (w : Track.Vec 7 α) : dot w x • y = dot w y • x := by
      conv => lhs; rw [hp]
      conv => rhs; rw [hp]
      rw [dot_smul,smul_smul,mul_comm]
    have h := uniform hx (fun a => if mag a = 1 then 1 else 0) unit_sum
    simp only [hit,eq,hy,ne_eq,not_false_eq_true,and_self,and_true]
    omega
  have he : y - dot u y • x ≠ 0 := sub_ne_zero.mpr hp
  obtain ⟨w,hw⟩ := dual he
  let v := w + (-dot w x) • u
  have hv : dot v x = 0 := by unfold v; rw [dot_shift,hu]; ring
  have hv' : dot v y = 1 := by
    have e : dot w (y - dot u y • x) = dot w y - dot w (dot u y • x) := by
      simp [dot,mul_sub,sum_sub_distrib]
    rw [e,dot_smul] at hw
    unfold v; rw [dot_shift]
    rw [← hw]; ring
  have hl := line (fun t => matching (dot t) x y) v
  simp only [matching,dot_shift,hv,hv',mul_zero,add_zero,mul_one,same_sum,← mul_sum] at hl
  have := uniform hx Sparse.nz nz_sum
  unfold matching
  omega

end Field7

end Sweep

end UnitriangularModularDiameter.FixedModulus
