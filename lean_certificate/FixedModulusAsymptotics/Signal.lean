module

public import FixedModulusAsymptotics.Three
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

abbrev V (d : ℕ) := Vec 3 (Fin (d+1))

structure Signal (d : ℕ) where
  key : V d
  form : V d → R
  gains : V d → ℕ
  resets : V d → ℕ

namespace Signal

def empty : Signal d := ⟨0,fun _ => 0,fun _ => 0,fun _ => 0⟩

/-- Keep the linear form of the last nonzero column, propagating
through intervening zeros by the default choice v = z. -/
def add (g : G) (s : Finset I) (b : Signal d) (l : I) : Signal d :=
  let y := vec g s l
  let t := b.form (C g l)
  ⟨if y = 0 then b.key else y,
   fun Y => if y = 0 then b.form Y + Y l*t else Y l,
   fun w => b.gains w + good (dot w b.key) (dot w y) t,
   fun w => b.resets w + hit (dot w) b.key y⟩

def signals (g : G) (s : Finset I) (l : List I) := l.foldl (add g s) empty

theorem snoc (g : G) (s : Finset I) (l : List I) (j : I) :
    signals g s (l++[j]) = add g s (signals g s l) j := by simp [signals]

theorem update (g A : G) (s : Finset I) (l : List I) (e : Fin d) (Y : V d) (v : R)
    (ha : ∀ a ∈ l, matrix A a = matrix g a) :
    (signals g s l).form (inc A e Y v) =
      (signals g s l).form Y + v*(signals g s l).form (C g e.castSucc) := by
  induction l using List.reverseRecOn with
  | nil => simp [signals,empty]
  | append_singleton l a ih =>
    rw [snoc]
    have h := ih (fun b hb => ha _ (List.mem_append_left _ hb))
    have he : inc A e Y v a = Y a + v*C g e.castSucc a := by
      rw [inc,ha _ (by simp)]; rfl
    simp only [add,he,h]
    split <;> ring

theorem hits (g : G) (s : Finset I) (l : List I) (w : V d) :
    (signals g s l).resets w = links (hit (dot w)) (l.map (vec g s)) := by
  have hm : mag (0:R) = 0 := by decide
  have aux (b : Signal d) (xs : List I) :
      (xs.foldl (add g s) b).resets w =
      b.resets w + hit (dot w) b.key (front (xs.map (vec g s))) +
        links (hit (dot w)) (xs.map (vec g s)) := by
    induction xs generalizing b with
    | nil => simp [hit,front,links]
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.map_cons,front,links]
      simp only [add]
      by_cases h : vec g s x = 0
      · simp [h,hit,hm]
      simp only [ite_eq_right h]; omega
  simpa [signals,hit,empty,hm] using aux empty l

end Signal

def sites (p j : I) := seg p j id
def cols (g : G) (s : Finset I) (l : List I) := l.map (vec g s)

theorem at_sites (g : G) (s : Finset I) (p j : I) :
    cols g s (sites p j) = seg p j (vec g s) := by
  simp [cols,sites,seg,List.map_ofFn,Function.comp_def]

def visible (g : G) (s : Finset I) (l : List I) (w : V d) :=
  ((cols g s l).map (fun x => nz (dot w x))).sum

end Three

end Sweep

end UnitriangularModularDiameter.FixedModulus
