module

public import ExactDiameters.Seven.CompositeCover
public import CompositeRows
import Mathlib.Tactic.Ring

/-! # Factoring the inverse residual in the sparse bands -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack

set_option autoImplicit false

open FoldedSix.Chinese Fin.CommRing

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {c : Classes}

theorem reflected_end (b u : E 5) : endCol (mirror u) (mirror b) = col (mirror (mul b u)) := by
  rw [endCol_eq]
  simp only [col,mirror,mul,push_inj]
  repeat' first | constructor | ac_rfl

theorem color_add (b u : E 5) : shade (mul b u) = (shade b + shade u)%2 := by
  let sum (x : E 5) := x.a01+x.a12+x.a23+x.a34+x.a45+x.a56
  have he : sum (mul b u) = sum b + sum u := by simp only [sum,mul]; ac_rfl
  change (sum (mul b u)).val % 2 = ((sum b).val % 2 + (sum u).val % 2) % 2
  rw [he,Fin.val_add,Nat.mod_mod_of_dvd _ (show 2 ∣ 5+1 by decide),Nat.add_mod]

theorem separate (p : Lift 5 (E 5)) (h r : ℕ) :
    mul (factor p r).left (inv (join 5 h 0)) = mul p.build (inv (join 5 h r)) := by
  have he : mul (join 5 h 0) (join 5 0 r) = join 5 h r := by
    simp [mul,join,head,dropDigit,zero]
  apply Function.LeftInverse.injective (show Function.LeftInverse pack decode from pack_decode)
  change decode (mul (mul p.build (inv (join 5 0 r))) (inv (join 5 h 0))) = _
  rw [← he,decode_mul,decode_mul,decode_inv,decode_inv,decode_mul,decode_inv,decode_mul,
    mul_inv_rev,mul_assoc]

theorem verifyRow_eq (z : Aux) (a : Stock c) (h r : ℕ) (p : Lift 5 (E 5)) :
    let u := inv (join 5 h 0)
    verifyRow z a u (mirror u) (shade u) p.score (factor p r) =
      rowCase z.ps (accept6 z a) p h r := by
  let u := inv (join 5 h 0)
  let b := (factor p r).left
  have h1 : (factor p r).color = shade b := rfl
  have h2 : (factor p r).reflected = mirror b := rfl
  have he : mul b u = mul p.build (inv (join 5 h r)) := separate p h r
  change verifyRow z a u (mirror u) (shade u) p.score (factor p r) = _
  rw [verifyRow,h1,h2,reflected_end,← color_add,he]
  have hb (x y u : Bool) : (x || y || (x || u)) = (y || (x || u)) := by
    cases x <;> cases y <;> rfl
  dsimp only [rowCase,accept6]
  exact hb _ _ _

theorem all_map_eq {α β : Type} (l : List α) (f : α → β) (g : β → Bool)
    (u : α → Bool) (he : ∀ i, g (f i) = u i) :
    (l.map f).all g = l.all u := by
  rw [List.all_map,show g ∘ f = u from funext he]

theorem blockTest_eq (z : Aux) (a : Stock c) (l : List (Sparse 5)) (h : ℕ) :
    blockTest z a (l.map indexed) h = testBlock z.ps (accept6 z a) l h := by
  dsimp only [blockTest,testBlock]
  apply all_map_eq
  intro x
  have hv : endCol (join 5 h 0) x.back / 6 < width 5 5 := by
    rw [endCol_eq]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (col_lt _)
  dsimp only [indexed]
  rw [atV_ofFn _ hv]
  apply all_map_eq
  intro r
  split
  · rw [Vector.getElem_ofFn]
    exact verifyRow_eq z a h r x.p
  · exact verifyRow_eq z a h r x.p

theorem directFast_eq (z : Aux) (a : Stock c) (t d : ℕ) :
    directFast z a t d = direct z.ps (accept6 z a) t d := by
  have he := funext (blockTest_eq z a (sparse z.ps t))
  simp only [directFast,direct,he]

theorem checkFast_eq (n d : ℕ) (ts : List ℕ) :
    checkFast n d ts = check6 n d ts := by
  have he (z : Aux) {c : Classes} (a : Stock c) :
      bandFast z a d = costBand z a d := by
    funext t
    simp only [bandFast,costBand,directFast_eq]
  simp only [checkFast,check6,verify6,verifyFast,he]

end UnitriangularModularDiameter.Exact.Frames.SizeSeven.Stack
