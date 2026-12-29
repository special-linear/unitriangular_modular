module

public import ExactDiameters.Insertion.GapValues
import Mathlib.Tactic.FinCases

/-! # Identifying the two triples and their optimal signs -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.GapSearch

set_option autoImplicit false

open Insertion

variable {m r c : ℕ} [NeZero m] {w : Word 2} {right : Bool}
    {s : Features w m 3} {f : Features w m r} {u v : Side m}

theorem separate {x y : ZMod m} {i j : ℕ} (h : x.val + m*i = y.val + m*j) :
    x = y ∧ i = j := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have he := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he
  rw [he] at h
  exact ⟨ZMod.val_injective m he,Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (Nat.add_left_cancel h)⟩

theorem middle_inj {x y : Middle m} (h : middleKey x = middleKey y) : x = y := by
  obtain ⟨ha,hb⟩ := separate h
  obtain ⟨hc,hd⟩ := separate hb
  exact Prod.ext ha (Prod.ext hc (ZMod.val_injective m hd))

def code (right : Bool) (u : Side m) :=
  ((triple right u 2).val*m+(triple right u 1).val)*m+(triple right u 0).val

omit [NeZero m] in
theorem code_eq (right : Bool) (u : Side m) :
    code right u = (triple right u 0).val + m*((triple right u 1).val + m*(triple right u 2).val) := by
  unfold code
  ring

theorem code_inj (h : code right u = code right v) : u = v := by
  rw [code_eq, code_eq] at h
  obtain ⟨ha,hb⟩ := separate h
  obtain ⟨hc,hd⟩ := separate hb
  have he := ZMod.val_injective m hd
  funext i
  cases right <;> fin_cases i <;> first | exact ha | exact hc | exact he

theorem code_lt (h : (triple right u 2).val ≤ m/2) : code right u < size m := by
  have step (i j : ℕ) (hij : i < j) (z : ZMod m) : i*m + z.val < j*m := by
    have hh := Nat.mul_le_mul_right m hij
    rw [Nat.succ_mul] at hh
    have := ZMod.val_lt z
    omega
  exact step _ _ (step _ _ (Nat.lt_succ_of_le h) _) _

theorem one_sign (right : Bool) (u : Side m) :
    code right u < size m ∨ code right (-u) < size m := by
  have h : triple right (-u) 2 = -triple right u 2 := by cases right <;> rfl
  by_cases hu : (triple right u 2).val ≤ m/2
  · exact Or.inl (code_lt hu)
  right
  apply code_lt
  have hne : triple right u 2 ≠ 0 := by intro he; simp [he] at hu
  let : NeZero (triple right u 2) := ⟨hne⟩
  rw [h, ZMod.val_neg_of_ne_zero]
  omega

omit [NeZero m] in
theorem raw_lane {x : UInt64} {t : Fin 5 → ZMod m}
    (h : Raw m c x t) (hc : c ≤ 10) (i : Fin 5) :
    lane x (11*i.val).toUInt64 % m = (t i).val := by
  obtain ⟨a,rfl,ha,he⟩ := h
  rw [lane_proj (fun i => by have := ha i; omega), ← he i, ZMod.val_natCast]

theorem stored_record (hm : m ≤ 20) (hm' : 2 ≤ m) {a b : UInt64}
    (h : Stored m (bases right s f) (code right u) c a b) :
    ∃ p, Record.Valid s f p ∧ p.side = u ∧ p.cost ≤ c ∧
      (encode right p.side p.vector).lo = a ∧ (encode right p.side p.vector).hi = b := by
  obtain ⟨x,hx,hc,he,rfl,rfl⟩ := h
  obtain ⟨p,hp,hpc,h₁,h₂,h₃⟩ := made_record hm hm' hx
  have hk : sideKey m x = code right p.side := by
    change (lane x.side (11*(2 : Fin 5).val).toUInt64 % m*m +
      lane x.side (11*(1 : Fin 5).val).toUInt64 % m)*m +
      lane x.side (11*(0 : Fin 5).val).toUInt64 % m = _
    rw [raw_lane h₁ hc 2, raw_lane h₁ hc 1, raw_lane h₁ hc 0]
    rfl
  exact ⟨p,hp,code_inj (hk.symm.trans he),hpc,(raw_reduce h₂ hc).symm,(raw_reduce h₃ hc).symm⟩

end UnitriangularModularDiameter.Exact.GapSearch
