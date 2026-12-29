module

public import FixedModulusAsymptotics.Upper.Windows.Group
import FixedModulusAsymptotics.Upper.Schedules.PathBound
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

namespace Window
variable [NeZero m]

theorem short (j : I) (k b : ℕ) (hk : b ≤ k) (hb : b ≤ j.val) (g : G)
    (hg : Fixed (j.val-b) g) (ht : Tail j.val g) :
    ∃ n, Cost g n ∧ n ≤ k*budget m k*b := by
  induction b generalizing g with
  | zero =>
    have he : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i l
      change matrix g i l = M i l
      by_cases hl : j < l
      · exact congrFun (ht l hl) i
      by_cases hi : i.val < j.val
      · rw [hg i hi]
      by_cases he : l = i
      · subst l; rw [matrix_diagonal, Matrix.one_apply_eq]
      rw [matrix_of_lt g (show l < i by omega), Matrix.one_apply_ne (Ne.symm he)]
    subst g
    exact ⟨0,trivialCost,by simp⟩
  | succ b ih =>
    let i : I := ⟨j.val-(b+1),by omega⟩
    obtain ⟨A,hc',ht',hv,hf⟩ := adjust g i (M i) (Ioc i j) k j.val (by
      intro l hl
      obtain ⟨ha,hb'⟩ := mem_Ioc.mp hl
      exact ⟨ha,by simp [i]; omega,hb'⟩)
    obtain ⟨n,hn,hc⟩ := ih (by omega) (by omega) (g*A) (by
      intro l hl
      by_cases h : l = i
      · subst l; funext a; rw [hv]
        split
        · rfl
        rename_i ha
        by_cases he : j < a
        · exact congrFun (ht a he) i
        simp only [mem_Ioc,not_and] at ha
        rcases lt_or_eq_of_le (le_of_not_gt (fun h => ha h (le_of_not_gt he))) with h|h
        · rw [matrix_of_lt _ h,Matrix.one_apply_ne h.ne.symm]
        subst a; rw [matrix_diagonal,Matrix.one_apply_eq]
      exact hf l h (hg l (by simp [Fin.ext_iff,i] at h; omega))) (ht.mul ht')
    have hh := hn.mul hc'.inv
    rw [mul_inv_cancel_right] at hh
    refine ⟨_,hh,?_⟩
    rw [Nat.mul_succ]
    exact Nat.add_le_add hc (Nat.mul_le_mul_right _ (by simp [i]; omega))

variable (c : Window m)

def coeff (h : ℕ) := c.rate h + 2*err (m := m)
def width (h : ℕ) := 2*(h*h)+2
def linear (h : ℕ) := 2*c.fixedCost h + 2*c.denom h * (width h*budget m (width h))

theorem account {h n l t N a : ℕ} (ht : t ≤ h*h) (ht' : t ≤ N)
    (ha : a = N+h*h) (hh : 0 < h)
    (hn : c.denom h*n ≤ c.rate h*N*(h*h+t) + c.fixedCost h*(h*h) + extra m h N*min (h*h) h)
    (hl : 2*c.denom h*l ≤ c.coeff h*(N-t)^2 + c.linear h*(N-t)) :
    2*c.denom h*(l+n) ≤ c.coeff h*a^2 + c.linear h*a := by
  rw [min_eq_right (by nlinarith : h ≤ h*h)] at hn
  have hc : c.denom h*n ≤ c.coeff h*N*(h*h+t) + c.fixedCost h*(h*h+t) := by
    unfold extra at hn
    unfold coeff
    linarith [Nat.zero_le (err (m := m)*N*t), Nat.zero_le (c.fixedCost h*t)]
  have he : a = (N-t)+(h*h+t) := by omega
  have hf : 2*c.fixedCost h*(h*h+t) ≤ c.linear h*(h*h+t) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hg := Nat.mul_le_mul_left (c.coeff h*(h*h+t)) (show 2*N ≤ 2*(N-t)+(h*h+t) by omega)
  rw [he]
  linarith

theorem reduce (ok : Offer c) (h : ℕ) (hh : 0 < h) (a : ℕ) (j : I) (ha : a ≤ j.val)
    (g : G) (hg : Fixed (j.val-a) g) (ht : Tail j.val g) :
    ∃ n, Cost g n ∧ 2*c.denom h*n ≤ c.coeff h*a^2 + c.linear h*a := by
  induction a using Nat.strong_induction_on generalizing g j with
  | ind a ih =>
    by_cases hsmall : a ≤ width h
    · obtain ⟨n,hn,hb⟩ := short j _ a hsmall ha g hg ht
      refine ⟨n,hn,?_⟩
      unfold linear
      linarith [Nat.mul_le_mul_left (2*c.denom h) hb,Nat.zero_le (c.fixedCost h*a),
        Nat.zero_le (c.coeff h*a^2)]
    unfold width at hsmall
    let r : Fin d := ⟨j.val-a+h*h,by omega⟩
    let b : I := ⟨j.val-a,by omega⟩
    let s := Ico b r.castSucc
    have hr : r.val = j.val-a+h*h := rfl
    have hsize : s.card = h*h := by simp [s,r,b]
    have hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+(h*h+2) := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      exact ⟨hu,by simp [Fin.le_def,b] at hl; omega⟩
    obtain ⟨H,n,t,ht',htH,hF,hn,hc⟩ := c.batch ok h (j.val-r.val) g r j s
      (by omega) le_rfl (by
        intro i hi; simp at hi
        exact hg i (by omega)) ht hsub hsize.le (by
        intro i hi hn
        exact hg i (Fin.lt_def.mp (lt_of_not_ge (fun he => hn (mem_Ico.mpr ⟨he,hi⟩)))))
    rw [hsize] at hn ht'
    let j' : I := ⟨j.val-t,by omega⟩
    have he : j'.val = j.val-t := rfl
    have hpos : 0 < h*h := Nat.mul_pos hh hh
    obtain ⟨l,hl,hb⟩ := ih (j.val-r.val-t) (by omega) j' (by omega) H
      (by rw [show j'.val - (j.val-r.val-t) = r.val by omega]; exact hF) htH
    exact ⟨_,hc l hl,c.account ht' (by omega) (by omega) hh hn hb⟩

theorem upper (ok : Offer c) :
    upperCoefficient m ≤ (c.target : ℝ)/(4*c.scale) := by
  apply ge_of_tendsto (linear_limit ((c.target:ℝ)/(4*c.scale))
    (3*(err (m := m):ℝ)/(4*c.scale)))
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hp := c.pos
  have hpos : 0 < h := hh
  have hu := Paths.of_cost (m := m) (a := 2*c.denom h) (b := c.coeff h) (c.linear h)
    (by unfold denom; positivity) (fun d g =>
      c.reduce ok h hh d (Fin.last d) le_rfl g (by intro i hi; simp at hi)
        (by intro i hi; simp at hi; omega))
  apply hu.trans_eq
  simp only [coeff,rate,denom,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

end Window

end Sweep

end UnitriangularModularDiameter.FixedModulus
