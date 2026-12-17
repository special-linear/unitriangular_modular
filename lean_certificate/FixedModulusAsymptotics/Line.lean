module

public import FixedModulusAsymptotics.MeanGraph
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


/-- A row of occupied cells with an external budget for adjacent taps.
The row is written from left to right, the transpose of the column
notation in R1–R5. -/
inductive Steps : List (ZMod m) → List (ZMod m) → ℕ → Prop
  | refl (xs) : Steps xs xs 0
  | tap (a b : ZMod m) (z : ℤ) : Steps [a,b] [a,b+z*a] z.natAbs
  | append {xs ys us vs n k} : Steps xs ys n → Steps us vs k →
      Steps (xs++us) (ys++vs) (n+k)
  | trans {xs ys zs n k} : Steps xs ys n → Steps ys zs k → Steps xs zs (n+k)
  | weaken {xs ys n k} : Steps xs ys n → n ≤ k → Steps xs ys k

namespace Steps

variable {xs ys : List (ZMod m)} {n : ℕ}

theorem length (h : Steps xs ys n) : xs.length = ys.length := by
  induction h <;> simp_all

theorem rev (h : Steps xs ys n) : Steps ys xs n := by
  induction h with
  | refl => exact .refl _
  | tap a b z => simpa using tap a (b+z*a) (-z)
  | append _ _ h₁ h₂ => exact h₁.append h₂
  | trans _ _ h₁ h₂ => rw [add_comm]; exact h₂.trans h₁
  | weaken _ h ih => exact ih.weaken h

theorem cons (h : Steps xs ys n) (x : Z) : Steps (x::xs) (x::ys) n :=
  by simpa using (refl [x]).append h

theorem after (h : Steps xs ys n) (t : List Z) : Steps (xs++t) (ys++t) n :=
  by simpa using h.append (refl t)

end Steps

def shift (a : Z) (l : List Z) := l.map (·+a)

theorem gather (a x : Z) (l : List Z) :
    ∃ t, Steps (x::l) (x::t) l.length ∧
      Steps ((x+a)::shift a l) ((x+a)::t) l.length := by
  induction l generalizing x with
  | nil => exact ⟨[],.refl _,.refl _⟩
  | cons y l ih =>
    obtain ⟨t,h,h'⟩ := ih y
    refine ⟨(y-x)::t,?_,?_⟩
    · have hh := (h.cons x).trans ((Steps.tap x y (-1)).after t)
      simpa [sub_eq_add_neg] using hh
    have hh := (h'.cons (x+a)).trans ((Steps.tap (x+a) (y+a) (-1)).after t)
    simp only [shift,List.map_cons,List.cons_append,List.nil_append,Int.cast_neg,Int.cast_one,neg_one_mul,List.length_cons,Int.natAbs_neg,Int.natAbs_one] at *
    rw [show y+a+ -(x+a) = y-x by ring] at hh
    exact hh

theorem first [NeZero m] (x y : Z) (l : List Z) : Steps (1::x::l) (1::y::l) m := by
  have hh := (Steps.tap 1 x ((y-x).val:ℤ)).after l
  have hd := (y-x).val_lt
  simpa using hh.weaken (show (((y-x).val:ℤ)).natAbs ≤ m by rw [Int.natAbs_natCast]; omega)

/-- Add a constant to all cells except the fixed source, on arbitrary
initial data. -/
theorem spread [NeZero m] (a : Z) (l : List Z) :
    Steps (1::l) (1::shift a l) (2*l.length+m) := by
  cases l with
  | nil => exact (Steps.refl _).weaken (by omega)
  | cons x l =>
    obtain ⟨t,h,h'⟩ := gather a x l
    exact (((h.cons 1).trans (first x (x+a) t)).trans (h'.rev.cons 1)).weaken (by simp; omega)

/-- A sparse mask, with the sum of absolute coefficients as its weight. -/
inductive Mask (a : ZMod m) : List (ZMod m) → List (ZMod m) → ℕ → Prop
  | nil : Mask a [] [] 0
  | cons {xs ys n} (x : ZMod m) (z : ℤ) : Mask a xs ys n →
      Mask a (x::xs) ((x+z*a)::ys) (z.natAbs+n)
  | weaken {xs ys n k} : Mask a xs ys n → n ≤ k → Mask a xs ys k

namespace Mask

variable {xs ys : List (ZMod m)} {n k : ℕ} {a : ZMod m}

theorem same (a : Z) (l : List Z) : Mask a l l 0 := by
  induction l with
  | nil => exact .nil
  | cons x l ih => simpa using cons x 0 ih

theorem append {us vs : List (ZMod m)} (h : Mask a xs ys n) (h' : Mask a us vs k) :
    Mask a (xs++us) (ys++vs) (n+k) := by
  induction h with
  | nil => simpa
  | cons x z _ ih => simpa [add_assoc] using cons x z ih
  | weaken _ hh ih => exact ih.weaken (by omega)

theorem length (h : Mask a xs ys n) : xs.length = ys.length := by
  induction h <;> simp_all

/-- Apply the taps from the far end back toward the source. Overlapping
pairs are allowed because the predecessor has not yet been changed. -/
theorem couple (h : Mask a xs ys n) (x : Z) :
    ∃ t, Steps (x::t) (x::xs) n ∧
      Steps ((x+a)::shift a t) ((x+a)::shift a ys) n := by
  induction h generalizing x with
  | nil => exact ⟨[],.refl _,.refl _⟩
  | @cons l r n y z _ ih =>
    obtain ⟨t,h,h'⟩ := ih (y-z*x)
    refine ⟨(y-z*x)::t,?_,?_⟩
    · have hh := (h.cons x).trans ((Steps.tap x (y-z*x) z).after l)
      simpa [add_comm n] using hh
    have hh := (h'.cons (x+a)).trans ((Steps.tap (x+a) (y-z*x+a) z).after (shift a r))
    have he : y-z*x+a+z*(x+a) = y+z*a+a := by ring
    simpa only [he,shift,List.map_cons,List.cons_append,List.nil_append,add_comm n] using hh
  | weaken _ hh ih =>
    obtain ⟨t,h,h'⟩ := ih x
    exact ⟨_,h.weaken hh,h'.weaken hh⟩

theorem translate [NeZero m] (h : Mask a xs ys n) :
    Steps (1::xs) (1::ys) (4*xs.length+2*n+3*m) := by
  cases xs with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.length.symm
    subst ys; exact (Steps.refl _).weaken (by omega)
  | cons x l =>
    obtain ⟨y,r,rfl⟩ : ∃ y r, ys = y::r := by have := h.length; cases ys <;> simp_all
    have he : ∃ k ≤ n, Mask a l r k := by
      generalize h1 : x::l = L at h
      generalize h2 : y::r = T at h
      induction h with
      | nil => simp at h1
      | cons _ _ h _ =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h1
        obtain ⟨_,rfl⟩ := List.cons.inj h2
        exact ⟨_,by omega,h⟩
      | weaken _ hh ih =>
        obtain ⟨k,hk,h⟩ := ih h1 h2
        exact ⟨_,hk.trans hh,h⟩
    obtain ⟨k,hk,hm⟩ := he
    obtain ⟨t,h₁,h₂⟩ := hm.couple x
    have h₃ := ((h₁.rev.cons 1).trans (spread a (x::t))).trans (h₂.cons 1)
    have h₄ := (h₃.trans (spread a (x::r)).rev).trans (first x y r)
    have hlen := h₁.length
    have := hm.length
    apply h₄.weaken
    simp at *
    omega

end Mask

end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
