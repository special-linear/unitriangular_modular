module

public import FixedModulusAsymptotics.Upper.Binary.BinaryCover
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


/-- Partial accumulation in the provisional column sweep. -/
def flux (g : G) (j : I) (y : Row d) (a i : I) :=
  matrix g i j + ∑ l ∈ Ico a j, matrix g i l * y l

def out (g : G) (j i : I) (y : Row d) (a : I) := matrix g i a - flux g j y a i

def empty (g : G) (j i a : I) : Prop := ∀ l ∈ Ico a j, matrix g i l = 0

instance decideEmpty (g : G) (j i a : I) : Decidable (empty g j i a) := by
  unfold empty; infer_instance

def credit (g : G) (j i : I) (y : Row d) (a : I) :=
  if empty g j i a then 1 else wt (out g j i y a)

theorem credit_eq (g : G) (j i : I) (y : Row d) (a : I) [Decidable (empty g j i a)] :
    credit g j i y a = if empty g j i a then 1 else wt (out g j i y a) := by
  unfold credit; congr

def input (g : G) (c j : I) (x : Data (Ioo c j)) : Row d :=
  fun l => matrix g⁻¹ l j + imageAt g (Ioo c j) l x

def saved (g : G) (p c j i : I) (x : Data (Ioo c j)) :=
  amount (Ioo p j) (input g c j x) + ∑ a ∈ Ioo p j, credit g j i (input g c j x) a

def gain (g : G) (p c j i : I) (x : Data (Ioo c j)) :=
  saved g p c j i x + amount (Ioo c j) (embed _ x)

theorem out_eq (g : G) (c j i a : I) (x : Data (Ioo c j)) :
    out g j i (input g c j x) a = out g j i (input g c j 0) a -
      form g (Ioo c j) i (Ico a j) x := by
  simp [out,flux,input,form_eval,mul_add,Finset.sum_add_distrib]
  ring

theorem offset : ∀ a b c : F,
    covered a b ≤ wt (c+a) + wt (c+b) + wt (c+(a+b)) + wt c := by decide

theorem offset' : ∀ a b c : F,
    covered a b ≤ wt (c-a) + wt (c-b) + wt (c-(a+b)) + wt c := by decide

theorem combineMasks (g : G) (hp : p ≤ c) (hj : c < j) (h : Can g p c j i) :
    ∃ x : Data (Ioo c j),
      3*(4*(Ioo c j).card + (cross g (Ioc p c) (Ioo c j)).rank + 2*(Ioo p j).card) ≤
        9*gain g p c j i x + 7*amount (Ioo p j) (matrix g i) + 3*saved g p c j i 0 := by
  classical
  let J := Ioo c j
  let D := Ioo p j
  obtain ⟨x,y,hc,hb⟩ := cover g hp hj h
  have ha : coverage D (imageAt g J) x y ≤
      amount D (input g c j x) + amount D (input g c j y) +
      amount D (input g c j (x+y)) + amount D (input g c j 0) := by
    unfold amount coverage
    simp only [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro a _
    simp only [input,map_add,map_zero,add_zero]
    exact offset _ _ _
  have hz : coverage J (coord J) x y = amount J (embed J x) +
      amount J (embed J y) + amount J (embed J (x+y)) := by
    unfold coverage amount
    simp only [← Finset.sum_add_distrib,covered,map_add,Pi.add_apply]
    rfl
  let C (z : Data J) := ∑ a ∈ D, credit g j i (input g c j z) a
  have hr : 2*D.card ≤ C x + C y + C (x+y) + C 0 := by
    rw [show 2*D.card = ∑ _ ∈ D, 2 by simp [mul_comm]]
    unfold C
    simp only [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro a ha'
    simp only [credit_eq]
    split
    · decide
    next hn =>
      unfold empty at hn
      push Not at hn
      have hh := hc a ha' hn
      rw [out_eq _ _ _ _ _ x,out_eq _ _ _ _ _ y,out_eq _ _ _ _ _ (x+y),map_add]
      exact hh.ge.trans (offset' _ _ _)
  rw [hz] at hb
  have he : 3*(4*J.card + (cross g (Ioc p c) J).rank + 2*D.card) ≤
      3*(gain g p c j i x + gain g p c j i y + gain g p c j i (x+y)) +
        7*amount D (matrix g i) + 3*saved g p c j i 0 := by
    unfold gain saved
    unfold C at hr
    unfold J D at *
    omega
  by_contra! h'
  have := h' x
  have := h' y
  have := h' (x+y)
  unfold J D at he
  omega

end Two

end Sweep

end UnitriangularModularDiameter.FixedModulus
