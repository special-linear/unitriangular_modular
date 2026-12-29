module

public import ExactDiameters.Frames.Transfer.FitEight
public import ExactDiameters.Frames.Transfer.FrameRange

/-! # Parity of a residual modulo four -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.SizeEight

set_option autoImplicit false

open Fin.CommRing

theorem accurate7 : Relay.Cluster.Accurate (SizeSeven.model 3) := by
  intro _ b
  have h := congrArg ZMod.val (parity_length (by decide : 2 ∣ 4) (SizeSeven.decode b))
  simp only [parity, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc, ZMod.val_natCast] at h
  exact h

theorem accurate8 : Relay.Cluster.Accurate (model 3) := by
  intro _ b
  have h := congrArg ZMod.val (parity_length (by decide : 2 ∣ 4) (decode b))
  simp only [parity, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc, ZMod.val_natCast] at h
  exact h

theorem shade_add (b g : E 3) : shade (mul b g) = (shade b + shade g)%2 := by
  let a := fun x : E 3 => x.a01 + x.a12 + x.a23 + x.a34 + x.a45 + x.a56 + x.a67
  have h : a (mul b g) = a b + a g := by
    simp only [a,mul]
    ac_rfl
  change (a (mul b g)).val % 2 = ((a b).val%2 + (a g).val%2)%2
  rw [h,Fin.val_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 3+1),Nat.add_mod]

theorem aligned4 : Relay.Cluster.Aligned (SizeSeven.model 3) (z := ops 3) (adjacent 3) := by
  intro he x b
  have hm := accurate8 he ((ops 3).inv ((adjacent 3).embed b))
  rw [(model 3).len_inv,← accurate8 he] at hm
  have hh : (ops 3).shade ((adjacent 3).embed b) = (SizeSeven.ops 3).shade b := by
    simp [ops,shade,adjacent,SizeSeven.ops,SizeSeven.shade]
  change shade (mul x _) = _
  rw [shade_add]
  change ((ops 3).shade x + (ops 3).shade ((ops 3).inv ((adjacent 3).embed b)))%2 = _
  rw [hm,hh,accurate7 he,Nat.add_mod_mod]

end UnitriangularModularDiameter.Exact.Frames.SizeEight
