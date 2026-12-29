module

public import FixedModulusAsymptotics.Upper.Radix.Taps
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

variable {b : ℕ}

theorem readWord (w : Word b) (g : Unitriangular b 19) (x : Dig b)
    (hx : ∀ i : Fin b, matrix g 0 i.succ = x i) :
    ∀ i : Fin b, matrix (g * w.eval 19) 0 i.succ = run w (1:R) x i := by
  induction w generalizing g x with
  | nil => simpa [Word.eval,run] using hx
  | cons a w ih =>
    change ∀ i, matrix (g * (X a.1 a.2 * Word.eval w 19)) 0 i.succ =
      run w 1 (act a 1 x) i
    rw [← mul_assoc]
    apply ih
    intro i
    by_cases hi : i = a.1
    · subst i
      rw [col,hx,act]; simp only [↓reduceIte]
      have hp : matrix g 0 a.1.castSucc = prev (1:R) x a.1 := by
        unfold prev
        split
        next h =>
          rw [← hx]
          congr 1; exact Fin.ext (by simp; omega)
        next h =>
          rw [show a.1.castSucc = 0 from Fin.ext (by simp; omega),matrix_diagonal]
      rw [hp]
    rw [other _ _ _ _ _ (by simpa using hi),hx]
    simp [act,hi]

theorem realize (hb : 11 ≤ b) (x : Dig b) (n : ℕ) (h : Capped [1] (List.ofFn x) n) :
    ∃ w : Word b, w.length ≤ n ∧ run w 1 0 = x := by
  let r : Fin b := ⟨0,by omega⟩
  let v : Fin (b+1) → R := Fin.cons 1 x
  have hp : Plan r v 1 0 1 [1] 0 := by
    refine .visit r.castSucc rfl (Or.inl ?_) (.done ?_)
    · rw [matrix_diagonal,one_mul,Nat.cast_one]
    intro j hj
    rw [show j = r.castSucc from Fin.ext (by change j.val = 0; omega),matrix_diagonal]
    exact (Fin.cons_zero (α := fun _ => R) 1 x).symm
  obtain ⟨g,hg,_,hv⟩ := h.chain.extend isUnit_one hp le_rfl (by simp) (by
    intro j hj k hk
    rw [List.getElem_ofFn]
    let i : Fin b := ⟨j,by simpa using hj⟩
    rw [show k = i.succ from Fin.ext (by simp [i]; omega)]
    exact (Fin.cons_succ (α := fun _ => R) 1 x i).symm)
  obtain ⟨w,rfl,hw⟩ := (edist_le_iff_exists_word g n).mp (by simpa using hg 1)
  have he := readWord w 1 0 (by
    intro i
    exact Matrix.one_apply_ne (by simp [Fin.ext_iff]))
  refine ⟨w,hw,funext fun i => ?_⟩
  rw [← he,one_mul,show (0 : Fin (b+1)) = r.castSucc from rfl,hv]
  exact Fin.cons_succ (α := fun _ => R) 1 x i

structure Book (b : ℕ) where
  word : Dig b → Word b
  correct : ∀ x, run (word x) 1 0 = x
  limit : ∀ x, (word x).length ≤ 9*b

theorem books {r : ℝ} (hd : DigitPrice r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℕ, 11 ≤ b → ∃ W : Book b,
      ∑ x, ((W.word x).length : ℝ) ≤ 19^b * (r*b+K) := by
  obtain ⟨K,hK⟩ := hd
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro b hb
  obtain ⟨c,hc,hm⟩ := hK b hb
  let e : Dig b ≃ Dig b := Equiv.arrowCongr Fin.revPerm (Equiv.refl R)
  have hs (x : Dig b) : Capped [1] (List.ofFn x) (c (e x)) := by
    have he : (List.ofFn (e x)).reverse = List.ofFn x := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      have hib : i < b := by simpa using hi'
      rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
      change x (Fin.rev _) = _
      congr 1
      exact Fin.ext (by simp [Fin.rev] at *; omega)
    rw [← he]
    exact hc _
  choose w hw hv using fun x => realize hb x _ (hs x)
  have hl (x : Dig b) : (w x).length ≤ 9*b := by
    have aux {S l n} (h : Capped S l n) : n ≤ 9*l.length := by
      induction h <;> simp; omega
    exact (hw x).trans (by simpa using aux (hs x))
  refine ⟨⟨w,hv,hl⟩,?_⟩
  calc
    _ ≤ ∑ x, (c (e x):ℝ) := Finset.sum_le_sum fun x _ => Nat.cast_le.mpr (hw x)
    _ = ∑ x, (c x:ℝ) := e.sum_comp (fun x => (c x:ℝ))
    _ ≤ _ := hm.trans (by gcongr; exact le_max_left _ _)

end Lift

end Radix

end UnitriangularModularDiameter.FixedModulus
