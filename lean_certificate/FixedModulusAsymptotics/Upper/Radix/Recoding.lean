module

public import FixedModulusAsymptotics.Upper.Radix.WordBook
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

namespace Book

variable (W : Book b)


def digit (v : Vec b) : Dig b := embed 1 v

def w (v : Vec b) := W.word (digit v)

def up (v : Vec b) : Vec b := fun i => run (W.w v).inverse 1 v i / 19

theorem exact_div (v : Vec b) (i : Fin b) :
    19 * W.up v i = run (W.w v).inverse 1 v i := by
  apply Int.mul_ediv_cancel'
  have he : embed (1:R) (run (W.w v).inverse 1 v) = 0 := by
    rw [← scale]
    simp only [Int.cast_one,mul_one]
    change run (W.word (digit v)).inverse 1 (digit v) = _
    conv_lhs => arg 3; rw [← W.correct (digit v)]
    rw [undo]
  have hi := congrFun he i
  simp only [embed,mul_one,Pi.zero_apply] at hi
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp hi

theorem rebuild (v : Vec b) (q : Z) :
    run (W.w v) q (embed (19*q) (W.up v)) = embed q v := by
  have he : embed (19*q) (W.up v) = embed q (run (W.w v).inverse 1 v) := by
    funext i; simp only [embed,← W.exact_div]; push_cast; ring
  rw [he]
  simpa only [Int.cast_one,one_mul,redo] using
    scale (W.w v) 1 (run (W.w v).inverse 1 v) q

def carry : ℕ → Vec b → Vec b
  | 0, v => v
  | j+1, v => carry j (W.up v)

def price : ℕ → Vec b → ℕ
  | 0, _ => 0
  | j+1, v => (W.w v).length + price j (W.up v)

def stream : (k : ℕ) → Vec b → Fin k → Dig b
  | 0, _ => Fin.elim0
  | j+1, v => Fin.cons (digit v) (stream j (W.up v))

/-- The triangular digit recursion is injective modulo the full power. -/
theorem recover (k : ℕ) (u v : Vec b) (h : W.stream k u = W.stream k v) :
    embed (1 : ZMod (19^k)) u = embed 1 v := by
  induction k generalizing u v with
  | zero => simp; exact Subsingleton.elim _ _
  | succ k ih =>
    have hw : W.w u = W.w v := by
      have := congrFun h 0
      simp only [stream,Fin.cons_zero] at this
      rw [w,w,this]
    have hh := ih (W.up u) (W.up v) (funext fun i => by
      simpa only [stream,Fin.cons_succ] using congrFun h i.succ)
    rw [← W.rebuild,← W.rebuild v,hw]
    congr 1
    funext i
    have hi := congrFun hh i
    simp only [embed,mul_one] at hi ⊢
    obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (W.up u i - W.up v i) (19^k)).mp
      (by rw [Int.cast_sub,hi,sub_self])
    have hd : (↑(19^(k+1):ℕ):ℤ) ∣ (W.up u i - W.up v i)*19 :=
      ⟨z,by rw [hz,pow_succ,Nat.cast_mul]; push_cast; ring⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_mul,Int.cast_sub] at this
    push_cast at this
    rwa [← sub_eq_zero,← sub_mul]

def addShift {k : ℕ} (u : Vec b) (z : Fin b → ZMod (19^k)) : Vec b :=
  fun i => u i + (z i).val

theorem bijective (k : ℕ) (u : Vec b) :
    Function.Bijective (fun z : Fin b → ZMod (19^k) => W.stream k (addShift u z)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro z z' h
    funext i
    have hh := congrFun (W.recover k _ _ h) i
    simpa [embed,addShift] using hh
  simp [Dig,R,ZMod.card,← pow_mul,mul_comm]


def bill : (k : ℕ) → (Fin k → Dig b) → ℝ
  | 0, _ => 0
  | k+1, x => ((W.word (x 0)).length:ℝ) + bill k (fun i => x i.succ)

theorem bill_price (k : ℕ) (u : Vec b) : W.bill k (W.stream k u) = W.price k u := by
  induction k generalizing u with
  | zero => simp [bill,price]
  | succ k ih => simp [bill,price,w,stream,ih]

theorem total {C : ℝ} (hc : ∑ x, ((W.word x).length:ℝ) ≤ 19^b*C) (k : ℕ) :
    ∑ x, W.bill k x ≤ (19^b:ℝ)^k * (k*C) := by
  induction k with
  | zero => simp [bill]
  | succ k ih =>
    rw [← (Fin.consEquiv (n := k) fun _ => Dig b).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,bill,Fin.cons_zero,Fin.cons_succ,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum]
    have he : Fintype.card (Dig b) = 19^b := by simp [Dig,R,ZMod.card]
    rw [Fintype.card_fun,Fintype.card_fin,he]
    push_cast
    refine (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    ring

/-- Average over one shift shared by every block. -/
theorem select {C : ℝ} (hc : ∑ x, ((W.word x).length:ℝ) ≤ 19^b*C)
    (k : ℕ) (u : Fin B → Vec b) :
    ∃ z : Fin b → ZMod (19^k), ((∑ i, W.price k (addShift (u i) z) : ℕ):ℝ) ≤ B*(k*C) := by
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun z _ => h z)
  simp only [Nat.cast_sum] at hh
  rw [Finset.sum_comm] at hh -- commute the block and shift indices
  apply (not_le_of_gt hh)
  have he (i : Fin B) : ∑ z : Fin b → ZMod (19^k), (W.price k (addShift (u i) z):ℝ)
      ≤ (19^b:ℝ)^k * (k*C) := by
    refine le_trans (le_of_eq ?_) (W.total hc k)
    exact Fintype.sum_equiv (Equiv.ofBijective _ (W.bijective k (u i))) _ _
      (fun z => (W.bill_price _ _).symm)
  refine (Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_
  simp [ZMod.card,← pow_mul]
  rw [mul_comm b k]
  ring


end Book

end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
