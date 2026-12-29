module

public import FixedModulusAsymptotics.Upper.Sweeps.Push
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

def fee (b c x : R) := mag ((x-b)*c) + mag (b*c)

def charge (c x : R) := min (fee c c x) (fee (-c) c x)

theorem mag_neg [NeZero m] (x : R) : mag (-x) = mag x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mag,mag,ZMod.neg_val,ite_eq_right hx,Nat.sub_sub_self x.val_lt.le,min_comm]

variable [NeZero m]

theorem column_word (p j : I) (hp : p < j) (x : I → R) (hz : ∀ i ≤ p, x i = 0)
    (c a : R) (hc2 : c*c = 1) :
    ∃ U : G, Fixed (p.val+1) U ∧ Tail j.val U ∧
      Cost U (((win p j x).map (charge c)).sum +
        if a = c ∨ a = -c then 0 else 2*m) ∧
      ∀ l, matrix U l j = M l j + if l < j then a*x l else 0 := by
  induction j using Fin.induction generalizing a with
  | zero => simp at hp
  | succ e ih =>
    have he : e.succ.val = e.castSucc.val + 1 := rfl
    have hl' : e.castSucc < e.succ := by simp [Fin.lt_def]
    by_cases hl : p < e.castSucc
    · let i := e.castSucc
      obtain ⟨b,hb,hb'⟩ : ∃ b : R, (b = c ∨ b = -c) ∧ fee b c (x i) = charge c (x i) := by
        unfold charge
        rcases le_total (fee c c (x i)) (fee (-c) c (x i)) with h|h
        · exact ⟨c,.inl rfl,(min_eq_left h).symm⟩
        exact ⟨-c,.inr rfl,(min_eq_right h).symm⟩
      obtain ⟨V,hf,ht,hc,hv⟩ := ih hl b
      rw [ite_eq_left hb,Nat.add_zero] at hc
      have hb2 : b*b = c*c := by rcases hb with rfl|rfl <;> ring
      obtain ⟨U,hu,hut,_,hw,huf⟩ := push 1 V e ((x i-b)*a) (b*a) hc ht
      simp only [one_mul] at hw
      refine ⟨U,huf _ (by simp [Fin.lt_def] at hl; omega) hf,hut,hu.weaken ?_,?_⟩
      · rw [win_end _ _ hl,List.map_append,List.sum_append,List.map_singleton,
          List.sum_singleton,add_assoc]
        change _ + fee b a (x i) ≤ _ + charge c (x i) + _
        split
        · rename_i h
          rw [add_zero,← hb']
          rcases h with rfl|rfl <;> simp [fee,mag_neg]
        unfold fee mag
        have := ((x i-b)*a).val_lt
        have := (b*a).val_lt
        omega
      intro l
      rw [hw,hv]
      change M l e.succ + _ * M l i + _ * (M l i + _) = _
      rcases lt_trichotomy l i with h|rfl|h
      · rw [Matrix.one_apply_ne h.ne,ite_eq_left h,ite_eq_left (show l < e.succ by omega)]
        have hh : b*b = 1 := by rw [hb2]; exact hc2
        rw [show b*a*(0+b*x l) = a*x l by rw [zero_add,show b*a*(b*x l) = b*b*(a*x l) by ring,hh,one_mul]]; ring
      · simp [i,Fin.lt_def]; ring
      rw [Matrix.one_apply_ne h.ne.symm,ite_eq_right (not_lt.mpr h.le),
        ite_eq_right (by omega : ¬ l < e.succ)]
      ring
    exact ⟨1,fixedOne _,.one,trivialCost.weaken (Nat.zero_le _),fun l => by
      change M l _ = _
      split
      · rw [hz l (by omega),mul_zero,add_zero]
      rw [add_zero]⟩

end Sweep

end UnitriangularModularDiameter.FixedModulus
