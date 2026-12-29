module

public import FixedModulusAsymptotics.Upper.Radix.Carry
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

variable {b B : ℕ}


def flat (x : Fin B → List Z) := (List.ofFn x).flatten

theorem flat_len {n : ℕ} (x : Fin B → List Z) (h : ∀ i, (x i).length = n) :
    (flat x).length = B*n := by
  induction B with
  | zero => simp [flat]
  | succ B ih =>
    rw [flat,List.ofFn_succ,List.flatten_cons,List.length_append,h, Nat.succ_mul,add_comm]
    exact congrArg (· + n) (ih (fun i => x i.succ) (fun _ => h _))

theorem flat_steps (x y : Fin B → List Z) (c : Fin B → ℕ)
    (h : ∀ i, Steps (x i) (y i) (c i)) : Steps (flat x) (flat y) (∑ i, c i) := by
  induction B with
  | zero => simp [flat]; exact .refl _
  | succ B ih =>
    simp only [flat,List.ofFn_succ,List.flatten_cons,Fin.sum_univ_succ]
    exact (h 0).append (ih (fun i => x i.succ) (fun i => y i.succ)
      (fun i => c i.succ) (fun i => h i.succ))

theorem flat_mask {n : ℕ} {a : ZMod m} (x y : Fin B → List Z)
    (h : ∀ i, Mask a (x i) (y i) n) : Mask a (flat x) (flat y) (B*n) := by
  induction B with
  | zero => simp [flat]; exact .nil
  | succ B ih =>
    simp only [flat,List.ofFn_succ,List.flatten_cons,Nat.succ_mul]
    rw [add_comm (B*n)]
    exact (h 0).append (ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ))

theorem point_mask (a : Z) (x : Fin b → Z) (z : Vec b) :
    Mask a (List.ofFn x) (List.ofFn fun i => x i + z i*a) (∑ i, (z i).natAbs) := by
  induction b with
  | zero => simp; exact .nil
  | succ b ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    exact .cons _ _ (ih (fun i => x i.succ) (fun i => z i.succ))

/-- The two scratch cells precede the data. A mask loads the same
scale into the first cell of every block. -/
def cell (a : Z) (x : Fin b → Z) := a :: 0 :: List.ofFn x

def row (a : Z) (x : Fin B → Fin b → Z) := flat (fun i => cell a (x i))

@[simp] theorem row_len (a : Z) (x : Fin B → Fin b → Z) :
    (row a x).length = B*(b+2) :=
  flat_len _ (by intro i; simp [cell])

theorem load [NeZero m] (a : Z) (x : Fin B → Fin b → Z) :
    Steps (1::row 0 x) (1::row a x) (6*(B*(b+2))+3*m) := by
  have hh : Mask a (row 0 x) (row a x) (B*1) := by
    apply flat_mask
    intro i
    simpa [cell] using Mask.cons 0 1 (Mask.same a (0 :: List.ofFn (x i)))
  exact hh.translate.weaken (by rw [row_len]; nlinarith)

def view (q : Z) (x : Fin B → Vec b) : Fin B → Fin b → Z := fun i => embed q (x i)

namespace Book

variable (W : Book b)

/-- Run j digits with a single scale q in the first scratch cell.
The second cell is cleared between digits. -/
theorem localGroup (h j d : ℕ) (hj : d+j ≤ h) (q : Z) (v : Vec b) :
    Steps (cell q (embed (19^(d+j)*q) (W.carry j v))) (cell q (embed (19^d*q) v))
      (W.price j v + j*(2*19^h)) := by
  induction j generalizing d v with
  | zero => simpa [price,carry] using Steps.refl (cell q (embed (19^d*q) v))
  | succ j ih =>
    rw [show d+(j+1) = d+1+j by omega,carry,price]
    have hi := ih (d+1) (by omega) (W.up v)
    let t := (19:Z)^d*q
    have he (x : Fin b → Z) :
        Steps (cell q x) (q::t::List.ofFn x) (19^h) := by
      have hh := (Steps.tap q 0 ((19^d : ℕ):ℤ)).after (List.ofFn x)
      have hd : (19:ℕ)^d ≤ 19^h := by gcongr; omega
      simpa [t,cell] using hh.weaken (by simpa using hd : ((19^d:ℕ):ℤ).natAbs ≤ 19^h)
    rw [show (19:Z)^(d+1)*q = 19*t by unfold t; ring] at hi
    have hh := (execute (W.w v) t (embed (19*t) (W.up v))).cons q
    rw [W.rebuild] at hh
    exact (((hi.trans (he _)).trans hh).trans (he _).rev).weaken (by rw [Nat.succ_mul j]; omega)


def setup (m b B h : ℕ) := 2*(6*(B*(b+2))+3*m) + B*(h*(2*19^h))

theorem group [NeZero m] (h : ℕ) (q : Z) (v : Fin B → Vec b) :
    Steps (1::row 0 (view (19^h*q) (fun i => W.carry h (v i))))
      (1::row 0 (view q v)) ((∑ i, W.price h (v i)) + setup m b B h) := by
  have hh (i : Fin B) : Steps (cell q (embed (19^h*q) (W.carry h (v i))))
      (cell q (embed q (v i))) (W.price h (v i) + h*(2*19^h)) := by
    simpa using W.localGroup h h 0 (by omega) q (v i)
  have he := flat_steps _ _ _ hh
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at he
  exact (((load q _).trans (he.cons 1)).trans (load q _).rev).weaken (by unfold setup; omega)

theorem groups [NeZero m] (h g : ℕ) (q : Z) (v : Fin B → Vec b) :
    Steps (1::row 0 (view (19^(h*g)*q) (fun i => W.carry (h*g) (v i))))
      (1::row 0 (view q v)) ((∑ i, W.price (h*g) (v i)) + g*setup m b B h) := by
  induction g generalizing v q with
  | zero => simpa [carry,price] using Steps.refl (1::row 0 (view q v))
  | succ g ih =>
    simp only [show h*(g+1) = h+h*g by ring,W.carry_add,W.price_add,
      Finset.sum_add_distrib]
    rw [show (19:Z)^(h+h*g)*q = 19^(h*g)*(19^h*q) by ring]
    exact ((ih (19^h*q) (fun i => W.carry h (v i))).trans
      (W.group h q v)).weaken (by rw [Nat.succ_mul g]; omega)


end Book

end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
