module

public import FixedModulusAsymptotics.Upper.Radix.Blocks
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


def plane (m b B : ℕ) := 6*(B*(b+2))+3*m

theorem mask_data [NeZero m] (a : Z) (x y : Fin B → Fin b → Z) (z : Fin B → Vec b)
    (hz : ∀ i j, (z i j).natAbs ≤ 1) (he : ∀ i j, y i j = x i j + z i j*a) :
    Steps (1::row 0 x) (1::row 0 y) (plane m b B) := by
  have hh : Mask a (row 0 x) (row 0 y) (B*b) := by
    apply flat_mask
    intro i
    have hl := point_mask a (x i) (z i)
    rw [← funext (he i)] at hl
    have hc : ∑ j, (z i j).natAbs ≤ b :=
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hz i j)).trans_eq (by simp)
    simpa [cell] using Mask.cons 0 0 (Mask.cons 0 0 (hl.weaken hc))
  exact hh.translate.weaken (by rw [row_len]; unfold plane; nlinarith)

theorem bits [NeZero m] (l : ℕ) (q : Z) (x : Fin B → Vec b)
    (hx : ∀ i j, (x i j).natAbs < 2^l) :
    Steps (1::row (B := B) (b := b) 0 0) (1::row 0 (view q x)) (l*plane m b B) := by
  induction l generalizing q x with
  | zero =>
    have he : view q x = 0 := by
      funext i j
      have hh := hx i j
      have hz : x i j = 0 := by rw [pow_zero] at hh; omega
      simp [view,embed,hz]
    rw [he,zero_mul]; exact .refl _
  | succ l ih =>
    let t : Fin B → Vec b := fun i j => (x i j).tdiv 2
    have ht (i j) : (t i j).natAbs < 2^l := by
      have hh := hx i j
      rw [pow_succ] at hh
      unfold t
      rw [Int.natAbs_tdiv]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hh
    rw [Nat.succ_mul]
    refine (ih (2*q) t ht).trans (mask_data q _ _ (fun i j => (x i j).tmod 2) ?_ ?_)
    · intro i j
      rw [Int.natAbs_tmod]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
    intro i j
    simp only [view,t,embed]
    have he := congrArg (fun z : ℤ => (z:Z)) (Int.mul_tdiv_add_tmod (x i j) 2)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] at he
    conv_lhs => rw [← he]
    ring

theorem common [NeZero m] (x : Fin B → Fin b → Z) (z : Fin b → Z) :
    Steps (1::row 0 x) (1::row 0 (fun i j => x i j + z j)) (b*plane m b B) := by
  let y (s : Finset (Fin b)) : Fin B → Fin b → Z :=
    fun i j => x i j + if j ∈ s then z j else 0
  have aux (s : Finset (Fin b)) :
      Steps (1::row 0 x) (1::row 0 (y s)) (s.card*plane m b B) := by
    induction s using Finset.induction_on with
    | empty => simpa [y] using Steps.refl (1::row 0 x)
    | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
      refine ih.trans (mask_data (z j) _ _ (fun _ k => if k = j then 1 else 0) ?_ ?_)
      · intro i k; split <;> simp
      intro i k
      by_cases hk : k = j
      · subst k; simp [y,hj]
      simp [y,hk]
  simpa [y] using aux Finset.univ


def pack (u v : Fin B → Z) (x : Fin B → Fin b → Z) :=
  flat fun i => u i :: v i :: List.ofFn (x i)

@[simp] theorem pack_len (u v : Fin B → Z) (x : Fin B → Fin b → Z) :
    (pack u v x).length = B*(b+2) :=
  flat_len _ (by intro i; simp)

def scratch (m b B P : ℕ) := 4*(B*(b+2))+2*(B*(P+P))+3*m

/-- Fill both scratch cells of each block in base P. The mask is zero
on all occupied data. -/
theorem finish [NeZero m] (P : ℕ) (hp : 0 < P) (x : Fin B → Fin b → Z)
    (g : ℕ) (q : Z) (u v : Fin B → ℕ) (hu : ∀ i, u i < P^g) (hv : ∀ i, v i < P^g) :
    Steps (1::row 0 x) (1::pack (fun i => u i*q) (fun i => v i*q) x)
      (g*scratch m b B P) := by
  induction g generalizing q u v with
  | zero =>
    have he (i) : u i = 0 := by have := hu i; rw [pow_zero] at this; omega
    have hf (i) : v i = 0 := by have := hv i; rw [pow_zero] at this; omega
    simp only [he,hf,Nat.cast_zero,zero_mul]
    exact .refl _
  | succ g ih =>
    let u' (i) := u i / P
    let v' (i) := v i / P
    have hu' (i) : u' i < P^g := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_succ]; exact hu i)
    have hv' (i) : v' i < P^g := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_succ]; exact hv i)
    rw [Nat.succ_mul]
    apply (ih (P*q) u' v' hu' hv').trans
    have he : Mask q (pack (fun i => u' i*(P*q)) (fun i => v' i*(P*q)) x)
        (pack (fun i => u i*q) (fun i => v i*q) x) (B*(P+P)) := by
      apply flat_mask
      intro i
      have hh := Mask.cons ((u' i:Z)*((P:Z)*q)) ((u i % P:ℕ):ℤ)
        (Mask.cons ((v' i:Z)*((P:Z)*q)) ((v i % P:ℕ):ℤ) (Mask.same q (List.ofFn (x i))))
      have eq (a : ℕ) :
          (↑(a / P):Z)*((P:Z)*q) + (((a % P:ℕ):ℤ):Z)*q = a*q := by
        have hx := congrArg (fun t : ℕ => (t:Z)) (Nat.mod_add_div a P)
        simp only [Nat.cast_add,Nat.cast_mul] at hx
        rw [Int.cast_natCast]
        calc
          _ = ((↑(a%P):Z) + P*(↑(a/P):Z))*q := by ring
          _ = _ := by rw [hx]
      simp only [u',v',eq,Int.natAbs_natCast,add_zero] at hh
      exact hh.weaken (Nat.add_le_add (Nat.mod_lt _ hp).le (Nat.mod_lt _ hp).le)
    simpa only [pack_len,scratch] using he.translate


end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
