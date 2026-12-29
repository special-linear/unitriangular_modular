module

public import FixedModulusAsymptotics.Upper.Ternary.Conflict.EndGame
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

namespace Ternary

namespace Conflict

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three Pending

open Pending.Graph

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]


def fund (B : Columns) (l : List ℕ) (q : Q) :=
  w*(b*l.length - 11/243) - (graph B).adjusted l q

variable (B : Columns) (q : Ω → Q) (r : ℕ → Ω → R)

theorem initial {l : List ℕ} (h : ∀ x, (graph B).debt l (q x) = 0)
    (hp : avg (fun x => present (q x)) ≤ 1/3) :
    avg (fun x => fund B l (q x)) ≤ -(w*a*avg (fun x => present (q x))) := by
  let p := avg (fun x => present (q x))
  have h0 : 0 ≤ p := (avg_const (Ω := Ω) 0).symm.le.trans (avg_le fun x => by
    unfold present ind; split <;> norm_num)
  have he := mul_le_mul_of_nonneg_left (start_bound l.length p h0 hp) w_pos.le
  have ht := avg_le (Ω := Ω) (f := fun x => fund B l (q x))
    (g := fun x => w*(b*l.length - 11/243) - w*(E l.length +
      (P l.length-E l.length)*present (q x))) (by
        intro x
        rw [fund,adjusted,h,mul_zero,sub_zero]
        apply sub_le_sub_left
        apply mul_le_mul_of_nonneg_left _ w_pos.le
        cases q x with
        | none => simp [Graph.bonus,flags,Pending.reward,present,ind]
        | some u =>
          simpa [Graph.bonus,flags,Pending.reward,present,ind] using value_ge (l.map ((graph B).mark u)))
  rw [avg_sub,avg_const,avg_mul,avg_add,avg_const,avg_mul] at ht
  unfold p at he
  linarith

theorem single_mean {l : List ℕ} {j : ℕ} (h : Fresh r (j::l) q)
    (hj : ∀ x, before (q x) j) (hl : ∀ k ∈ l, j < k)
    (hp : avg (fun x => present (q x)) ≤ 2/3) :
    avg (fun x => singlePrice B j (q x) (r j x)) +
      avg (fun x => fund B l ((graph B).next j (q x) (r j x))) ≤
        c + avg (fun x => fund B (j::l) (q x)) ∧
    avg (fun x => present ((graph B).next j (q x) (r j x))) ≤ 2/3 := by
  obtain ⟨hb,he⟩ := (graph B).expected_step r h hj hl hp
  refine ⟨?_,he⟩
  have hz : avg (fun x => (nz (r j x):ℚ)) = 2/3 := by
    obtain ⟨e,hq,hr,_⟩ := h _ (by simp : j ∈ j::l)
    have hu := avg_cycle q (r j) (fun _ z => (nz z:ℚ)) e hq hr
    rw [hu,avg_const]
    have h1 : (1:R) ≠ 0 := by decide
    have h2 : (-1:R) ≠ 0 := by decide
    norm_num [mean3,nz,h1,h2]
  simp only [singlePrice,avg_sub,avg_mul,hz,fund,avg_const,List.length_cons,Nat.cast_succ]
  unfold advance at hb
  norm_num [w,c,b,beta]
  linarith

theorem end_fund (q : Q) :
    fund B [] q = -(w*terminal*present q) - w*11/243 := by
  cases q <;> simp [fund,adjusted,Graph.bonus,debt,flags,Pending.reward,E,value,Pending.loss,present,ind,P,C] <;> ring

def afterPair (q : Q) (u : R) := if u = 0 then q else none

theorem drop_mean (x : Ω → R) (hx : exposed q x)
    (hp : avg (fun z => present (q z)) ≤ 2/3) :
    avg (fun z => (nz (x z):ℚ)) - w*a*avg (fun z => present (afterPair (q z) (x z))) ≤
      c+e+avg (fun z => fund B [] (q z)) ∧
    avg (fun z => present (afterPair (q z) (x z))) ≤ 1/3 := by
  obtain ⟨s,hq,hs⟩ := hx
  have h1 : (1:R) ≠ 0 := by decide
  have h2 : (-1:R) ≠ 0 := by decide
  have ha := avg_cycle q x (fun p u => present (afterPair p u)) s hq hs
  have hb := avg_cycle q x (fun _ u => (nz u : ℚ)) s hq hs
  have he (p : Q) : mean3 (fun u => present (afterPair p u)) = 1/3*present p := by
    cases p <;> norm_num [mean3,afterPair,h1,h2,present,ind]
  simp only [he,avg_mul] at ha
  have hnz : mean3 (fun u => (nz u : ℚ)) = 2/3 := by norm_num [mean3,nz,h1,h2]
  rw [avg_const,hnz] at hb
  have hf (p : Q) : fund B [] p = - (w*terminal)*present p - w*11/243 := by
    rw [end_fund,neg_mul]
  simp only [ha,hb,hf,avg_sub,avg_const,avg_mul]
  norm_num [w,a,c,e,beta,terminal]
  constructor <;> linarith

end Conflict

end Ternary

end UnitriangularModularDiameter.FixedModulus
