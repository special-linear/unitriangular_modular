module

public import FixedModulusAsymptotics.Upper.Sweeps.Transit
public import FixedModulusAsymptotics.Upper.Windows.Finish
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


namespace Track

structure Rate (m : ℕ) where
  den : ℕ
  num : ℕ
  weight : ℕ
  overhead : ℕ → ℕ
  pos : 0 < den
  pot : ℕ → ℕ → ℕ → ℕ
  bound : ∀ T N S, T ≤ N → pot T N S ≤ weight*N

variable {d m : ℕ} [Fact (Nat.Prime m)]

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)

def Rate.Move (c : Rate m) (g : G) (r : Fin d) (j : I) (s : Finset I) (k : ℕ) :=
  ∃ i ∈ s, ∃ (H : G) (n : ℕ) (l : I), j.val-1 ≤ l.val ∧ l.val ≤ j.val ∧
    Tail l.val H ∧ matrix H i = M i ∧
    (∀ a, a < r.castSucc → a ≠ i → matrix g a = M a → matrix H a = M a) ∧
    c.den*n + c.pot (size H (s.erase i) r.succ l) (l.val-r.val) (s.erase i).card ≤
      c.num*(j.val-r.val)*(1+(j.val-l.val)) + c.pot (size g s r.succ j) (j.val-r.val) s.card + c.overhead k ∧
    ∀ b, Cost H b → Cost g (b+n)


namespace Rate
variable (c : Rate m)

def Valid := ∀ {d : ℕ} (g : Unitriangular d m) (r : Fin d) (j : Fin (d+1))
    (s : Finset (Fin (d+1))) (k : ℕ),
    r.succ < j → Head g r.succ k → Tail j.val g →
    s.Nonempty → (∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+k) →
    s.card ≤ k → c.Move g r j s k

variable (move : c.Valid)
include move in
theorem batch (h N : ℕ) (g : G) (r : Fin d) (j : I) (s : Finset I)
    (hj : r.val+2+s.card ≤ j.val) (hN : j.val-r.val ≤ N)
    (hg : Head g r.succ (h+2)) (ht : Tail j.val g)
    (hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+(h+2)) (hk : s.card ≤ h)
    (hf : ∀ i, i < r.castSucc → i ∉ s → matrix g i = M i) :
    ∃ (g' : G) (n t : ℕ), t ≤ s.card ∧ Tail (j.val-t) g' ∧ Fixed r.val g' ∧
      c.den*n ≤ c.num*N*(s.card+t) + c.overhead (h+2)*s.card + c.pot (size g s r.succ j) (j.val-r.val) s.card ∧
      ∀ l, Cost g' l → Cost g (l+n) := by
  induction s using Finset.strongInductionOn generalizing g j with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨g,0,0,by simp,ht,fun b hb => hf b hb (by simp),by simp,fun _ h => h⟩
    obtain ⟨i,hi,H,n,j',hlo,hup,htH,hHi,hH,hn,hc⟩ := move g r j s (h+2)
      (by simp [Fin.lt_def]; omega) hg ht hs hsub (by omega)
    have hpos := card_pos.mpr hs
    have hsize := card_erase_of_mem hi
    let t := j.val-j'.val
    have ht' : t ≤ 1 := by unfold t; omega
    have he : j'.val = j.val-t := by unfold t; omega
    have hsub' (a) (ha : a ∈ s.erase i) := hsub _ (mem_of_mem_erase ha)
    have hf' : ∀ a, a < r.castSucc → a ∉ s.erase i → matrix H a = M a := by
      intro a ha hne
      by_cases h : a = i
      · subst a; exact hHi
      exact hH a ha h (hf a ha (fun h' => hne (mem_erase.mpr ⟨h,h'⟩)))
    have hh : Head H r.succ (h+2) := by
      intro a ha
      simp only [Fin.val_succ] at ha
      apply hf' a (by simp [Fin.lt_def]; omega)
      intro he
      have := (hsub' a he).2
      omega
    obtain ⟨H',l,u,hu,hT,hF,hb,hc'⟩ := ih _ (erase_ssubset hi) H j' (by omega)
      (by omega) hh htH hsub' (by omega) hf'
    have h1 := hn.trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right (1+t) (Nat.mul_le_mul_left c.num hN)) _) _)
    refine ⟨H',l+n,t+u,by omega,by rw [← Nat.sub_sub,← he]; exact hT,hF,?_,
      fun x hx => by simpa only [add_assoc] using hc _ (hc' x hx)⟩
    rw [hsize] at hb h1
    have hh' : s.card = s.card-1+1 := by omega
    have hn' := congrArg (fun z => c.num*N*z) hh'
    have hk' := congrArg (fun z => c.overhead (h+2)*z) hh'
    linarith


def width (h : ℕ) := 2*h+2
def linear (h : ℕ) := 2*h*c.overhead (h+2) + (2*c.den)*h * (width h*budget m (width h))

omit [Fact (Nat.Prime m)] in
theorem account {h n l t N a : ℕ} (ht : t ≤ h) (ht' : t ≤ N)
    (ha : a = N+h)
    (hn : c.den*n ≤ c.num*N*(h+t) + c.overhead (h+2)*h + c.weight*N)
    (hl : (2*c.den)*h*l ≤ (c.num*h+c.weight)*(N-t)^2 + c.linear h*(N-t)) :
    (2*c.den)*h*(l+n) ≤ (c.num*h+c.weight)*a^2 + c.linear h*a := by
  have hc : c.den*h*n ≤ (c.num*h+c.weight)*N*(h+t) + h*c.overhead (h+2)*(h+t) := by
    linarith [Nat.mul_le_mul_left h hn,Nat.zero_le (c.weight*N*t),Nat.zero_le (h*c.overhead (h+2)*t)]
  have he : a = (N-t)+(h+t) := by omega
  have hf : 2*h*c.overhead (h+2)*(h+t) ≤ c.linear h*(h+t) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hg := Nat.mul_le_mul_left ((c.num*h+c.weight)*(h+t)) (show 2*N ≤ 2*(N-t)+(h+t) by omega)
  rw [he]
  linarith

include move in
theorem reduce (h : ℕ) (hh : 0 < h) (a : ℕ) (j : I) (ha : a ≤ j.val)
    (g : G) (hg : Fixed (j.val-a) g) (ht : Tail j.val g) :
    ∃ n, Cost g n ∧ (2*c.den)*h*n ≤ (c.num*h+c.weight)*a^2 + c.linear h*a := by
  induction a using Nat.strong_induction_on generalizing g j with
  | ind a ih =>
    by_cases hsmall : a ≤ width h
    · obtain ⟨n,hn,hb⟩ := Window.short j _ a hsmall ha g hg ht
      refine ⟨n,hn,?_⟩
      unfold linear
      linarith [Nat.mul_le_mul_left ((2*c.den)*h) hb,Nat.zero_le (h*c.overhead (h+2)*a),
        Nat.zero_le ((c.num*h+c.weight)*a^2)]
    unfold width at hsmall
    let r : Fin d := ⟨j.val-a+h,by omega⟩
    let b : I := ⟨j.val-a,by omega⟩
    let s := Ico b r.castSucc
    have hr : r.val = j.val-a+h := rfl
    have hsize : s.card = h := by simp [s,r,b]
    have hsub : ∀ i ∈ s, i < r.castSucc ∧ r.val+2 ≤ i.val+(h+2) := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      exact ⟨hu,by simp [Fin.le_def,b] at hl; omega⟩
    obtain ⟨H,n,t,ht',htH,hF,hn,hc⟩ := c.batch move h (j.val-r.val) g r j s
      (by omega) le_rfl (by
        intro i hi; simp at hi
        exact hg i (by omega)) ht hsub hsize.le (by
        intro i hi hn
        exact hg i (Fin.lt_def.mp (lt_of_not_ge (fun he => hn (mem_Ico.mpr ⟨he,hi⟩)))))
    rw [hsize] at hn ht'
    let j' : I := ⟨j.val-t,by omega⟩
    have he : j'.val = j.val-t := rfl
    have hs := size_le g s r.succ j
    have hbnd := hn.trans (Nat.add_le_add_left (c.bound _ _ _
      (hs.trans (show j.val-r.succ.val ≤ j.val-r.val by simp; omega))) _)
    obtain ⟨l,hl,hb⟩ := ih (j.val-r.val-t) (by omega) j' (by omega) H
      (by rw [show j'.val - (j.val-r.val-t) = r.val by omega]; exact hF) htH
    exact ⟨_,hc l hl,c.account ht' (by omega) (by omega) hbnd hb⟩

include move in
theorem upper : upperCoefficient m ≤ (c.num:ℝ)/(2*c.den) := by
  apply ge_of_tendsto (linear_limit ((c.num:ℝ)/(2*c.den)) ((c.weight:ℝ)/(2*c.den)))
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hpos : 0 < h := hh
  have hu := Paths.of_cost (m := m) (a := (2*c.den)*h) (b := c.num*h+c.weight) (c.linear h)
    (by have := c.pos; positivity) (fun d g =>
      c.reduce move h hh d (Fin.last d) le_rfl g (by intro i hi; simp at hi)
        (by intro i hi; simp at hi; omega))
  apply hu.trans_eq
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have := c.pos
  field_simp

end Rate

end Track

end Sweep

end UnitriangularModularDiameter.FixedModulus
