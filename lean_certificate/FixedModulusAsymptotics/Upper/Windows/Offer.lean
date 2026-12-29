module

public meta import FixedModulusAsymptotics.Upper.Windows.Direct
public import FixedModulusAsymptotics.Upper.Windows.Direct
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

open Paths
variable [NeZero m]

def rowList (p j : I) (f : I → R) (t : ℕ) :=
  if t = 0 then win p j f ++ [f j] else win p j f

/-- t is the number of columns removed in addition to the chosen row. -/
def Offer (c : Window m) : Prop :=
  ∀ {d : ℕ} (g : Unitriangular d m) (p i j : Fin (d+1)) (k : ℕ),
    Head g p k → i ≤ p → p < j → Tail j.val g →
    ∃ (H : Unitriangular d m) (t n l b : ℕ), t ≤ 1 ∧ Tail (j.val-t) H ∧
      (∀ a ≤ p, matrix g a = (1 : SquareMatrix d m) a → matrix H a = (1 : SquareMatrix d m) a) ∧
      Chain m 1 [b] (rowList p j (matrix H i) t) l ∧
      c.scale*(n+l) ≤ tally c.price (win p j (matrix g i))*(1+t) + 1000*(k*budget m k+10) ∧
      ∀ a, Cost H a → Cost g (a+n)

omit [NeZero m] in
theorem clean_last (g : G) (p j : I) (h : p < j) : Clean g p (C g j) :=
  fun l hl hlg => by simp [C,hlg,Matrix.one_apply_ne (hl.trans_lt h).ne]

theorem Valid.single {u : ℕ} {f : ZMod m → ZMod m → Program} (h : Valid m u f)
    (xs : List R) (a : R) :
    ∃ n, Chain m 1 [u] (xs++[a]) n ∧ n ≤ tally (pairCost f) xs + 16 := by
  obtain ⟨l,hl,hb⟩ := h.direct [a] .nil
  rw [List.append_nil] at hl
  obtain ⟨n,hc,hn⟩ := h.direct xs hl
  simp [tally] at hb
  exact ⟨n,hc,by omega⟩

namespace Eight

theorem merge (xs : List Eight.R) :
    tally (pairCost prog8_1) xs + tally (pairCost prog8_3) xs + P xs ≤
      tally price xs + 12 := by
  match xs with
  | [] => simp [P,tally]
  | [a] => simp [P,tally,odd]; omega
  | a::b::l =>
    have h := merge l
    simp only [P,tally,price,List.map_cons,List.sum_cons] at h ⊢
    omega

theorem offer : Offer window := by
  intro d g p i j k hg hi hj ht
  let l := win p j (matrix g i)
  obtain ⟨n,hn,hb⟩ := check8_1.single l (matrix g i j)
  obtain ⟨n',hn',hb'⟩ := check8_3.single l (matrix g i j)
  have he := merge l
  let K := 1000*(k*budget 8 k+10)
  by_cases h : 6*n ≤ tally price l + K
  · exact ⟨g,0,0,n,1,by decide,ht,fun _ _ h => h,hn,by
      change 6*(0+n) ≤ tally price l * (1+0) + K; simpa,fun _ h => h⟩
  by_cases h' : 6*n' ≤ tally price l + K
  · exact ⟨g,0,0,n',3,by decide,ht,fun _ _ h => h,hn',by
      change 6*(0+n') ≤ tally price l * (1+0) + K; simpa,fun _ h => h⟩
  have hp := paired g p i j k hg hi hj _ (clean_last g p j hj) 1 (.inl rfl)
  obtain ⟨H,z,t,b,ht',hf,hc,hl,hr⟩ := hp.finish hi hj ht (by decide)
  refine ⟨H,1,z,t,b,le_rfl,ht',hf,hc,?_,hr⟩
  change 6*(z+t) ≤ tally price l * (1+1) + K
  have : credit (C g j i) ≤ 20 := by unfold credit; split <;> decide
  unfold K l at *
  omega

end Eight

namespace Six

theorem bound (xs : List Six.R) (f : Bool) :
    (P xs f).2 ≤ tally both xs + 24 + if (P xs f).1 then 4 else 0 := by
  match xs with
  | [] => simp [P]
  | [a] => simp [P,tally]; unfold base; split <;> omega
  | a::b::l =>
    have h := bound l f
    let F := (P l f).1
    have aux : ∀ (a b : Six.R) (u : Bool),
        (if u then 4 else 0) + (base b - if u then 2 else 0) +
          (base a - if flip u b then 2 else 0) ≤
          both (a,b) + (if flip (flip u b) a then 4 else 0) := by native_decide
    have he := aux a b F
    change (P l f).2 + (base b - if F then 2 else 0) +
      (base a - if flip F b then 2 else 0) ≤
      both (a,b) + tally both l + 24 + (if flip (flip F b) a then 4 else 0)
    unfold F at *
    omega

theorem merge (xs : List Six.R) :
    44*tally (pairCost prog6_1) xs + tally both xs = tally price xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a::b::l =>
    simp only [price,tally]
    linarith [merge l]

theorem offer : Offer window := by
  intro d g p i j k hg hi hj ht
  let l := win p j (matrix g i)
  obtain ⟨n,hn,hb⟩ := check6_1.single l (matrix g i j)
  let K := 1000*(k*budget 6 k+10)
  by_cases h : 52*n ≤ tally price l + K
  · exact ⟨g,0,0,n,1,by decide,ht,fun _ _ h => h,hn,by
      change 52*(0+n) ≤ tally price l * (1+0) + K; simpa,fun _ h => h⟩
  have hy := clean_last g p j hj
  obtain ⟨a,b,ha,hb',hs⟩ := tandem g p i j k hg hi hj _ _ hy hy 1 1 (.inl rfl) (.inl rfl)
  have hp : Scan g p i j (C g j) 1 (min a b) := by
    rcases le_total a b with h|h
    · rwa [min_eq_left h]
    rwa [min_eq_right h]
  obtain ⟨H,z,t,u,ht',hf,hc,hl,hr⟩ := Run.finish hi hj ht (by decide : (1:Six.R)*1=1) hp
  refine ⟨H,1,z,t,u,le_rfl,ht',hf,hc,?_,hr⟩
  change 52*(z+t) ≤ tally price l * (1+1) + K
  have he := merge l
  have hu := bound l (on (C g j i) (C g j i))
  have hr' : reserve (C g j i) (C g j i) ≤ 80 := by unfold reserve credit; split_ifs <;> decide
  have ha' := min_le_left a b
  have hb'' := min_le_right a b
  have h4 : (if (P l (on (C g j i) (C g j i))).1 then 4 else 0) ≤ 4 := by split <;> decide
  unfold K l at *
  omega

end Six

end Sweep

end UnitriangularModularDiameter.FixedModulus
