module

public import BinaryDuo
import Std.Tactic.BVDecide

/-! # Projection of a binary path onto the middle square -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep.Tower

set_option autoImplicit false

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def interiorStep (x : W) (p : Option (Fin 9)) :=
  match p with
  | none => x
  | some i => move9 i.val x

theorem advance_eq (n i : Nat) (x : W) (hn : n ≤ 10) :
    interiorStep x (project n i) = if 0 < i ∧ i+1 < n then move9 (i-1) x else x := by
  unfold project
  split
  · simp only [interiorStep,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (by omega : i-1 < 9)]
  · rfl

local macro "expose_steps" : tactic =>
  `(tactic| simp only [show UInt64.ofNat 0 = 0 from rfl,
    show UInt64.ofNat 1 = 1 from rfl,
    show UInt64.ofNat 2 = 2 from rfl,
    show UInt64.ofNat 3 = 3 from rfl,
    show UInt64.ofNat 4 = 4 from rfl,
    show UInt64.ofNat 5 = 5 from rfl,
    show UInt64.ofNat 6 = 6 from rfl,
    show UInt64.ofNat 7 = 7 from rfl,
    show UInt64.ofNat 8 = 8 from rfl,
    show UInt64.ofNat 9 = 9 from rfl])

theorem interior_step10 (g : Key) (i : Fin 9) :
    inner10 (move g i) = interiorStep (inner10 g) (project 9 i.val) := by
  have hc := (by decide : ∀ i : Fin 9,
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8) i
  rw [advance_eq _ _ _ (by decide)]
  cases g
  unfold move
  generalize i.val = m at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [inner10,move9,moveCol,Nat.toUInt64,units,triangle,Nat.reduceSub] <;> (try expose_steps) <;> bv_decide

theorem interior_step11 (g : Wide) (i : Fin 10) :
    inner11 (move11 g i) = interiorStep (inner11 g) (project 10 i.val) := by
  have hc := (by decide : ∀ i : Fin 10,
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9) i
  rw [advance_eq _ _ _ (by decide)]
  cases g
  unfold move11
  generalize i.val = m at hc ⊢
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [inner11,move9,moveCol,Nat.toUInt64,units,triangle,Nat.reduceSub] <;> (try expose_steps) <;> bv_decide

theorem middle11 (w : Route) (g : Wide) :
    inner11 (walk g w) = run (inner11 g) (middlePath w) := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    change inner11 (walk (move11 g i) w) = _
    rw [ih,interior_step11]
    simp only [middlePath,List.filterMap_cons]
    cases project 10 i.val <;> rfl

theorem middle10 (w : Path) (g : Key) :
    inner10 (travel g w) = run (inner10 g) (middlePath w) := by
  induction w generalizing g with
  | nil => rfl
  | cons i w ih =>
    change inner10 (travel (move g i) w) = _
    rw [ih,interior_step10]
    simp only [middlePath,List.filterMap_cons]
    cases project 9 i.val <;> rfl

theorem empty_inv11 (g : Wide) (he : g.w &&& 1023 = 0) :
    (inverse11 g).w &&& 1023 = 0 := by
  cases g
  simp only [inverse11,above,applyCol,columns,units] at *
  bv_decide

theorem empty_inv10 (g : Key) (he : g.v &&& 511 = 0) :
    (inverse g).v &&& 511 = 0 := by
  cases g
  simp only [inverse,applyCol,columns,units] at *
  bv_decide

theorem cut11_empty (x : W) (h : x &&& 1023 = 0) :
    ((x >>> (1 : W)) &&& (511 : W)) = 0 ∧ x &&& 1 = 0 := by bv_decide

theorem cut10_empty (x : W) (h : x &&& 511 = 0) :
    ((x >>> (1 : W)) &&& (255 : W)) = 0 ∧ x &&& 1 = 0 := by bv_decide

theorem vertical11 (g : Wide) :
    mirror (front (frame11 (inner11 g) 0 0 0)) = embed (flip (inner11 g)) := by
  cases g
  simp only [frame11,front,inner11,mirror,embed,flip,swap,Key.mk.injEq]
  bv_decide

theorem vertical10 (h : W) : flip (frame10 h 0 0 0).x >>> 56 = 0 := by
  simp only [frame10,flip,swap]
  bv_decide

end UnitriangularModularDiameter.Exact.DoubleSweep.Tower
