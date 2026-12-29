module

public import FixedModulusAsymptotics.Upper.Radix.DigitBook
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


namespace P5

namespace Book

variable (b : Book) (hl : b.loc.Labels) (hp : b.loc.Programs) (hv : b.valid = true)

/-- Unfold the unit used for canonicalization. The state now records
both the stored row and the current change of coordinates. -/
def graph (hl : b.loc.Labels) (hp : b.loc.Programs) (hv : b.valid = true) : Graph where
  State := Row × U
  start := (0,0)
  family := Set.range b.loc.levels
  source := ⟨0,hl.1⟩
  next := fun (s,u) a =>
    let x := letter u a
    (b.target s x,mul u (b.turn s x))
  price := fun (s,u) a => b.price s (letter u a)
  profile := fun (s,u) S => b.row s (b.loc.rotate u (index S))
  zero := fun _ _ => (b.spec hv).1 _
  bounded := fun _ => (b.spec hv).2.1 _ _
  step := by
    rintro ⟨s,u⟩ a _ ⟨i,rfl⟩
    obtain ⟨k,hk,h⟩ := (b.spec hv).2.2 s (letter u a) (b.loc.rotate u i)
    refine ⟨_,⟨_,rfl⟩,_,hk,b.loc.flow hp _ _ _ _ hk,?_⟩
    simp only [hl.2.1,hl.2.2.1,hl.2.2.2.1]
    exact h

def tab : ℕ → Array ℕ
  | 0 => #[]
  | j+1 =>
    let t := tab j
    let scale := 19^j
    Array.ofFn fun s : Row => ∑ a : R, (scale * b.price s (mag a) +
      (t[(b.target s (mag a)).val]?.getD 0))

def increment : Bool :=
  let t := b.tab 11
  let v := b.tab 12
  (List.range 66662).all (fun i =>
    decide ((v[i]?.getD 0) ≤ 19*(t[i]?.getD 0)+5157905671760816))

private theorem lookup_array {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    (Array.ofFn f)[i.val]?.getD 0 = f i := by simp [i.isLt]

theorem lookup (n : ℕ) (s : Row) (u : U) :
    (b.graph hl hp hv).W n (s,u) = (b.tab n)[s.val]?.getD 0 := by
  induction n generalizing s u with
  | zero => simp [Graph.W,tab]
  | succ n ih =>
    simp only [Graph.W,tab]
    rw [lookup_array]
    let e : R ≃ R :=
      ⟨fun a => a * (((u.val+1 : ℕ) : R)),fun a => a * ((((u.val+1 : ℕ) : R))⁻¹),
       hl.2.2.2.2.2.2 u,hl.2.2.2.2.2.1 u⟩
    apply Fintype.sum_equiv e
    intro a
    have hm : mag (e a) = letter u a := by
      change mag (a * ((u.val+1 : ℕ) : R)) = mag (((u.val+1 : ℕ) : R) * a); rw [mul_comm]
    rw [hm]
    exact congrArg (_+·) (ih (b.target s (letter u a)) (mul u (b.turn s (letter u a))))

theorem checked (hi : b.increment = true) : (b.graph hl hp hv).check := by
  simp only [increment,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hi
  rintro ⟨s,u⟩
  rw [b.lookup hl hp hv,b.lookup hl hp hv]
  exact hi s.val s.isLt

end Book

end P5

end Radix

end UnitriangularModularDiameter.FixedModulus
