module

public meta import FixedModulusAsymptotics.Upper.Ternary.Chain.DirectPath
public import FixedModulusAsymptotics.Upper.Ternary.Chain.DirectPath
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)


inductive Route : Col → List Col → Col → List Col → ℕ → Prop where
  | nil (y) : Route y [] y [] 0
  | cons {y z u l o n} (x t : R) (ht : t ≠ 0) :
    Route (Chain.advanceY x t z y) l u o n →
    Route y (z::l) u (Chain.tailCol x z y::o) (1+miss x t+n)

  | restart {y z u l o n} (a : R) (ha : a ≠ 0) :
    Route (a • z) l u o n → Route y (z::l) u (z::o) n

theorem Route.append {y u v : Col} {l o r t : List Col} {n k : ℕ} (h : Route y l u o n)
    (h' : Route u r v t k) : Route y (l++r) v (o++t) (n+k) := by
  induction h with
  | nil => simpa
  | cons x s hs _ ih =>
    rw [List.cons_append,List.cons_append,Nat.add_assoc]
    exact .cons x s hs (ih h')

  | restart a ha _ ih => exact .restart a ha (ih h')

theorem cost_row : ∀ a x t : R, a ≠ 0 → t ≠ 0 →
    mag ((t-x)/a) + mag (-(t/a)) = 1+miss x t := by native_decide

theorem seg_move (π : (I → R) →ₗ[R] Col) {g H : G} {p j : I}
    (h : ∀ l, p < l → l ≤ j → C H l = C g l) :
    seg p j (fun l => π (C H l)) = seg p j (fun l => π (C g l)) :=
  seg_eq fun l hl hj => congrArg π (h l hl hj)

theorem Route.apply (π : (I → R) →ₗ[R] Col) {y v : Col} {l o : List Col} {n : ℕ}
    (h : Route y l v o n) (p j : I) (hp : p ≤ j) (g : G) (ht : Tail j.val g)
    (a : R) (ha : a ≠ 0) (hy : π (C g p) = a • y) (hl : seg p j (fun k => π (C g k)) = l) :
    ∃ H : G, Tail j.val H ∧ (∀ k ≤ p, C H k = C g k) ∧ seg p j (fun k => π (C H k)) = o ∧
      (∀ k < p, matrix g k = M k → matrix H k = M k) ∧ ∀ t, Cost H t → Cost g (t+n) := by
  induction h generalizing g p a with
  | nil =>
    have : p = j := by have := congrArg List.length hl; simp at this; omega
    subst p
    exact ⟨g,ht,fun _ _ => rfl,hl,fun _ _ h => h,fun _ h => h⟩
  | @cons y z u l o n x t h1 _ ih =>
    have hlt : p < j := by have := congrArg List.length hl; simp at this; omega
    obtain ⟨e,rfl⟩ : ∃ e : Fin d, e.castSucc = p := ⟨⟨p.val,by omega⟩,rfl⟩
    have he : e.succ ≤ j := by simp [Fin.lt_def] at hlt; simp [Fin.le_def]; omega
    have hel : e.castSucc < e.succ := by simp [Fin.lt_def]
    rw [seg_start e j he,List.cons.injEq] at hl
    obtain ⟨rfl,hl⟩ := hl
    obtain ⟨A,htA,hA,hfA,hA',ha'⟩ := edge_move g e ((t-x)/a) j he ht
    have hn : C A e.succ = C g e.succ + ((t-x)/a) • C g e.castSucc := funext hA
    have hk : π (C A e.succ) = t • Chain.advanceY x t (π (C g e.succ)) y := by
      rw [hn,map_add,map_smul,hy,smul_smul,div_mul_cancel₀ _ ha,Chain.advanceY,
        smul_add,smul_smul,inv3 _ h1,one_smul,Chain.tailCol]
      module
    obtain ⟨B,htB,hB,hout,hfB,hb'⟩ := ih e.succ he A htA t h1 hk
      ((seg_move π (fun k h _ => hA' k h.ne')).trans hl)
    obtain ⟨H,htH,hH,hfH,hH',hc⟩ := edge_move B e (-(t/a)) j he htB
    refine ⟨H,htH,fun k h => ?_,?_,fun l hh h =>
      hfH l hh (hfB l (hh.trans hel) (hfA l hh h)),?_⟩
    · have hlt := h.trans_lt hel
      exact (hH' _ hlt.ne).trans ((hB _ hlt.le).trans (hA' _ hlt.ne))
    · rw [seg_start e j he,seg_move (H := H) (g := B) (p := e.succ) π
        (fun k h _ => hH' _ h.ne'),hout]
      congr 1
      have hh : C H e.succ = C B e.succ + (-(t/a)) • C B e.castSucc := funext hH
      rw [hh,hB _ le_rfl,hB _ hel.le,hA' _ hel.ne,hn,map_add,map_add,map_smul,map_smul,hy,
        smul_smul,smul_smul,neg_mul,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ ha,Chain.tailCol]
      module
    intro k hk'
    have hh := ha' _ (hb' _ (hc _ hk'))
    apply hh.weaken
    have := cost_row a x t ha h1
    omega

  | @restart y z u l o n b hb _ ih =>
    have hlt : p < j := by have := congrArg List.length hl; simp at this; omega
    obtain ⟨e,rfl⟩ : ∃ e : Fin d, e.castSucc = p := ⟨⟨p.val,by omega⟩,rfl⟩
    have he : e.succ ≤ j := by simp [Fin.lt_def] at hlt; simp [Fin.le_def]; omega
    have hel : e.castSucc < e.succ := by simp [Fin.lt_def]
    rw [seg_start e j he,List.cons.injEq] at hl
    obtain ⟨rfl,hl⟩ := hl
    obtain ⟨H,htH,hH,hout,hf,hc⟩ := ih e.succ he g ht b hb
      (by rw [smul_smul,inv3 _ hb,one_smul]) hl
    refine ⟨H,htH,fun k h => hH _ (h.trans hel.le),?_,fun l hh => hf _ (hh.trans hel),hc⟩
    rw [seg_start e j he,hout,hH _ le_rfl]

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
