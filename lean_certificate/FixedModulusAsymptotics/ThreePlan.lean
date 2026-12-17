module

public import FixedModulusAsymptotics.ThreeMean
public import FixedModulusAsymptotics.ThreeScan
public import FixedModulusAsymptotics.Rates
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


namespace Three

open Track

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

open Signal

def pot (T N b : ℕ) := min (616*T) (264*N) + 880*N*min b 20

def overhead (k : ℕ) := 50000 + 5000*(k*budget 3 k)
def rate : Rate 3 := ⟨880,1455,17864,overhead,by decide,pot,by
  intro T N S _
  unfold pot
  have := Nat.mul_le_mul_left (880*N) (min_le_right S 20)
  omega⟩

/-- Cap the support charge at the cost of making a fresh paired move.
This combines the second projection in M3.3 with the induction on the
remaining matrix. The final twenty rows can be paid for individually. -/
theorem plan (g : G) (s : Finset I) (l : List I) (hs : s.Nonempty)
    (N : ℕ) (hl : l.length ≤ N) :
    ∃ w, (∃ i ∈ s, w i ≠ 0) ∧
      ((∀ z, ∃ n t, Pass (dot w) 1 z (cols g s l) n t ∧
        880*n + pot t N (s.card-1) ≤ 1455*N + pot (support (cols g s l)) N s.card + 2000) ∨
      440*(6*l.length + 2*visible g s l w) + 264*N ≤
        2910*N + min (616*support (cols g s l)) (264*N) + 440*(signals g s l).gains w + 2000) := by
  let T := support (cols g s l)
  have he (w : V d) : ((cols g s l).map (fun x => pen (dot w x))).sum + visible g s l w =
      2*l.length := by
    clear hl
    induction l with
    | nil => simp [visible,cols]
    | cons x l ih =>
      have := zero (dot w (vec g s x))
      simp only [visible,cols,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  by_cases hk : s.card ≤ 20
  · obtain ⟨i,hi⟩ := hs
    refine ⟨1,⟨i,hi,by simp⟩,Or.inl (fun z => ?_)⟩
    obtain ⟨t,ht,_⟩ := basic _ (dot_zero (1:V d)) unit (cols g s l) 1 (by decide) z
    refine ⟨_,_,ht,?_⟩
    have := he 1
    have hh := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    have hp : 880*N*min s.card 20 = 880*N*min (s.card-1) 20 + 880*N := by
      rw [← Nat.mul_succ,show (min (s.card-1) 20).succ = min s.card 20 by omega]
    unfold pot
    omega
  by_cases ht : 616*T ≤ 264*N
  · obtain ⟨w,hw,h⟩ := few g s l (by omega)
    refine ⟨w,hw,.inr ?_⟩
    unfold T at ht
    omega
  by_cases ht' : 1 < T
  · obtain ⟨w,hw,hh⟩ := many g s l ht'
    refine ⟨w,hw,?_⟩
    by_cases h : 440*(6*l.length + 2*visible g s l w) + 264*N ≤
        2910*N + min (616*T) (264*N) + 440*(signals g s l).gains w + 2000
    · exact .inr h
    left
    intro z
    obtain ⟨t,hp,hb⟩ := basic _ (dot_zero w) unit (cols g s l) 1 (by decide) z
    refine ⟨_,_,hp,?_⟩
    unfold T at ht h
    unfold pot
    rw [show min s.card 20 = 20 by omega,show min (s.card-1) 20 = 20 by omega]
    have := he w
    unfold reward at hh
    rw [hits] at hh
    unfold cols at *
    omega
  obtain ⟨w,hw,h⟩ := few g s l (by omega)
  refine ⟨w,hw,.inr ?_⟩
  unfold T at ht'
  omega

end Three

end Sweep

end UnitriangularModularDiameter.FixedModulus
