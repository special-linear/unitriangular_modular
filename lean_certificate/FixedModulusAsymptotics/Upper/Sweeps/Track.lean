module

public import FixedModulusAsymptotics.Upper.Sweeps.Run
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


namespace Track

abbrev Vec (p : ℕ) (α : Type) := α → ZMod p
variable {m : ℕ} {α : Type} [Fintype α]
def live (x : Vec m α) : ℕ := if x = 0 then 0 else 1
def support (l : List (Vec m α)) := (l.map live).sum

def front : List (Vec m α) → Vec m α
  | [] => 0
  | x::xs => if x = 0 then front xs else x

variable [Fact (Nat.Prime m)]

def tap (u b x : (ZMod m)) := mag ((b-x)/u) + mag (b/u)
def norm (b r : (ZMod m)) (x w : Vec m α) := b⁻¹ • (x + (b-r) • w)

/-- The state w is the preceding provisional column divided by
its carrier u. The last two indices count taps and surviving support. -/
inductive Pass (f : Vec m α → (ZMod m)) : (ZMod m) → Vec m α → List (Vec m α) → ℕ → ℕ → Prop
  | nil {u w} : Pass f u w [] 0 0
  | cons {x w xs n t} {u b : (ZMod m)} : b ≠ 0 →
      Pass f b (norm b (f x) x w) xs n t →
      Pass f u w (x::xs) (tap u b (f x) + n) (live (x - f x • w) + t)

def pen (r : (ZMod m)) := if r = 0 then 2 else mag r
def hit (f : Vec m α → (ZMod m)) (x y : Vec m α) : ℕ :=
  if mag (f x) = 1 ∧ y ≠ 0 ∧ f x • y = f y • x then 1 else 0
def same (r s : (ZMod m)) : ℕ := if mag r ≠ 0 ∧ mag r = mag s then 1 else 0
def links (P : Vec m α → Vec m α → ℕ) : List (Vec m α) → ℕ
  | [] => 0
  | x::xs => P x (front xs) + links P xs

def bonus (f : Vec m α → (ZMod m)) (w y : Vec m α) : ℕ :=
  if y ≠ 0 ∧ y = f y • w then 1 else 0

def Rule (p : ℕ) [Fact (Nat.Prime p)] := ∀ u r : ZMod p, mag u = 1 →
    ∃ b : ZMod p, b ≠ 0 ∧ mag b = 1 ∧ tap u b r = pen r ∧ (mag r = 1 → b = r)

variable (f : Vec m α → (ZMod m)) (hf : f 0 = 0)

include hf in
theorem basic (unit : Rule m) (xs : List (Vec m α)) (u : (ZMod m)) (hu : mag u = 1) (w : Vec m α) :
    ∃ t, Pass f u w xs ((xs.map (fun x => pen (f x))).sum) t ∧
      t + links (hit f) xs + bonus f w (front xs) ≤ support xs := by
  induction xs generalizing u w with
  | nil => exact ⟨0,.nil,by simp [links,front,bonus,support]⟩
  | cons x xs ih =>
    obtain ⟨b,hb,hb',hc,hr⟩ := unit u (f x) hu
    obtain ⟨t,hp,ht⟩ := ih _ hb' (norm b (f x) x w)
    simp only [List.map_cons,List.sum_cons,← hc]
    refine ⟨_,.cons hb hp,?_⟩
    rw [links,front,show support (x::xs) = live x + support xs by simp [support]]
    by_cases hx : x = 0
    · have he : norm b 0 (0 : Vec m α) w = w := by simp [norm,smul_smul,hb]
      have h0 : mag (0 : (ZMod m)) = 0 := by simp [mag]
      simp [hx,hf,he,hit,h0,live] at ht ⊢
      omega
    rw [ite_eq_right hx]
    have h1 : live (x - f x • w) + bonus f w x ≤ live x := by
      unfold live bonus
      simp only [hx,ite_false,sub_eq_zero]
      simp only [ne_eq,hx,not_false_eq_true,true_and]
      split <;> omega
    have h2 : hit f x (front xs) ≤ bonus f (norm b (f x) x w) (front xs) := by
      unfold hit bonus
      split
      · rename_i h
        obtain ⟨hm,hy,he⟩ := h
        have he' := hr hm
        suffices hv : front xs = f (front xs) • norm b (f x) x w by simp only [ite_eq_left (And.intro hy hv),le_refl]
        subst b
        simp only [norm,sub_self,zero_smul,add_zero,smul_smul]
        calc
          front xs = (f x)⁻¹ • (f x • front xs) := by rw [inv_smul_smul₀ hb]
          _ = _ := by rw [he,smul_smul,mul_comm]
      omega
    omega

def matching (f : Vec m α → (ZMod m)) (x y : Vec m α) := same (f x) (f y)

def dot (w x : Vec m α) : (ZMod m) := ∑ a, w a*x a

@[simp] theorem dot_zero (w : Vec m α) : dot w 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (x : Vec m α) : dot 0 x = 0 := by simp [dot]

theorem dot_shift (x w v : Vec m α) (t : (ZMod m)) :
    dot (w+t • v) x = dot w x + t*dot v x := by
  simp [dot,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem dot_smul (x w : Vec m α) (t : (ZMod m)) : dot w (t • x) = t*dot w x := by
  simp [dot,mul_left_comm,mul_sum]

theorem dual {x : Vec m α} (h : x ≠ 0) : ∃ v, dot v x = 1 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! hh
    exact h (funext hh)
  refine ⟨fun i => if a = i then (x a)⁻¹ else 0,?_⟩
  simp [dot,ite_mul,ha]

variable [DecidableEq α]

theorem line (P : Vec m α → ℕ) (v : Vec m α) :
    ∑ w, ∑ t : (ZMod m), P (w+t • v) = m * ∑ w, P w := by
  rw [sum_comm]
  have he (t : (ZMod m)) : ∑ w, P (w+t • v) = ∑ w, P w :=
    Fintype.sum_equiv (Equiv.addRight (t • v)) _ _ fun _ => rfl
  simp [he,ZMod.card]

theorem uniform {x : Vec m α} (hx : x ≠ 0) (f : (ZMod m) → ℕ) {n : ℕ} (h : ∀ a, ∑ t : (ZMod m), f (a+t) = n) :
    m * ∑ w, f (dot w x) = Fintype.card (Vec m α)*n := by
  classical
  obtain ⟨v,hv⟩ := dual hx
  rw [← line (fun w => f (dot w x)) v]
  simp only [dot_shift,hv,mul_one,h,sum_const,card_univ,smul_eq_mul]

end Track

end Sweep

end UnitriangularModularDiameter.FixedModulus
