module

public import BinaryFast
meta import BinaryFast
import Std.Tactic.BVDecide

/-! # Verification of affine sweeps on a binary basis -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Affine (f : W → W) : Prop := ∀ x y, f (x ^^^ y) = f x ^^^ f y ^^^ f 0

private theorem affine_move (i : Nat) (x y z : W) :
    move9 i (x ^^^ y ^^^ z) = move9 i x ^^^ move9 i y ^^^ move9 i z := by
  unfold move9
  split
  · generalize i.toUInt64 = r
    bv_decide
  · rfl

theorem affine_run (w : Path) (x y z : W) :
    run (x ^^^ y ^^^ z) w = run x w ^^^ run y w ^^^ run z w := by
  induction w generalizing x y z with
  | nil => rfl
  | cons i w ih =>
    rw [run, affine_move, ih]
    rfl

theorem affine_act (s : Sweep) : Affine s.act := by
  intro x y
  unfold Sweep.act
  bv_decide

def unitBit : Nat → W
  | 0 => 1
  | i+1 => unitBit i <<< 1

private def partialSum (x : W) : Nat → W
  | 0 => 0
  | i+1 => partialSum x i ^^^ (x &&& unitBit i)

private theorem partial_full (x : W) : partialSum x 64 = x := by
  simp only [partialSum, unitBit]
  bv_decide

theorem affine_ext {f g : W → W} (hf : Affine f) (hg : Affine g) (hz : f 0 = g 0)
    (hu : ∀ i : Fin 64, f (1 <<< i.val.toUInt64) = g (1 <<< i.val.toUInt64)) (x : W) :
    f x = g x := by
  suffices ∀ i, i ≤ 64 → f (partialSum x i) = g (partialSum x i) by
    have := this 64 (Nat.le_refl _)
    rwa [partial_full] at this
  intro i hi
  induction i with
  | zero => exact hz
  | succ i ih =>
    have hlt : i < 64 := hi
    have he : unitBit i = 1 <<< i.toUInt64 :=
      (by native_decide : ∀ j : Fin 64, unitBit j.val = 1 <<< j.val.toUInt64) ⟨i,hlt⟩
    rw [partialSum, hf, hg, hz, ih (Nat.le_of_lt hlt), he]
    have maskBit (u : W) : x &&& (1 <<< u) = 0 ∨ x &&& (1 <<< u) = (1 <<< u) := by
      bv_decide
    rcases maskBit i.toUInt64 with h|h
    · rw [h,hz]
    · have h' : f (1 <<< i.toUInt64) = g (1 <<< i.toUInt64) := hu ⟨i,hlt⟩
      rw [h,h']

theorem compile_act {w : Path} (h : exactOn w = true) (x : W) :
    (compile w).act x = run x w := by
  simp only [exactOn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine affine_ext (affine_act _) (g := fun y => run y w) ?_ h.1 (fun i => h.2 i
    (List.mem_finRange _)) x
  intro a b
  simpa using affine_run w a b 0

theorem guides9 : ∀ i : Fin 256, correct 8 i.val = true := by native_decide
theorem guides10 : ∀ i : Fin 512, correct 9 i.val = true := by native_decide

theorem guide9_up {v : Nat} (hv : v < 256) (x : W) :
    (guide 8 v).up.act x = run x (prepare 8 v).up :=
  compile_act (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guides9 ⟨v,hv⟩)).1).2 x

theorem guide9_down {v : Nat} (hv : v < 256) (x : W) :
    (guide 8 v).down.act x = run x (prepare 8 v).down :=
  compile_act (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guides9 ⟨v,hv⟩)).1).1 x

theorem guide10_down {v : Nat} (hv : v < 512) (x : W) :
    (guide 9 v).down.act x = run x (prepare 9 v).down :=
  compile_act (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guides10 ⟨v,hv⟩)).1).1 x

end UnitriangularModularDiameter.Exact.DoubleSweep
