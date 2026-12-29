module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Joint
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

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}


theorem same_phase {y u : Col} (h : SweepPlan f B i l r s y u o n)
    (hz : ∀ z ∈ l, f z = 0) : f r.H = f s.H := by
  induction h with
  | nil => rfl
  | @cons _ _ _ z _ _ _ _ _ x _ _ _ ih =>
    rw [phase,hz z (by simp),mul_zero,add_zero]
    exact ih fun z h => hz _ (List.mem_cons_of_mem _ h)

def GoodRow (W : Space) (f : Read) := ∃ D ∈ W, f D = 1

variable {b : ℕ} {price : ℚ}

/-- On an invisible block, adjoin D of phase one to the suffix sum.
Retracting along D removes it while fixing every input and emitted column. -/
theorem planned (h : Closed f B i l b price) (hl : Held W l)
    (hw : GoodRow W f) (hs : s.H ∈ W)
    (hh : ready f s ∨ ∀ z ∈ l, f z = 0) :
    ∃ r o n t, r.H ∈ W ∧ (ready f s → ready f r) ∧ Held (reduce W f) o ∧
      Joint f B i l r s o n ∧ Paint o b t ∧ (n:ℚ) - beta*t ≤ price := by
  by_cases hv : ready f s
  · obtain ⟨r,hr,hp⟩ := h _ hv
    obtain ⟨o,n,t,ha,ho,hb⟩ := hp _ (fun _ => rfl)
    obtain ⟨hr',ho',tmp,x,y,hx,hy,hc⟩ := realize_plan (P := LinearMap.id) ha hl
      (fun _ _ => rfl) (fun _ _ => rfl) hs (W.smul_mem _ (in_space ha hl hs)) (reset_one _ hr)
    refine ⟨r,o,n,t,hr',fun _ => hr,ho',?_,ho,hb⟩
    rw [Joint,turn_ready hr,turn_ready hv]
    exact ⟨tmp,x,y,hx,hy,hc⟩
  have hz := hh.resolve_left hv
  obtain ⟨D,hD,hd⟩ := hw
  let S : Sum := ⟨s.Y,s.H+D⟩
  have he : f S.H = 1 := by simp [S,hd,show f s.H = 0 by simpa [ready] using hv]
  obtain ⟨r,hr,hp⟩ := h S (by unfold ready; rw [he]; exact one_ne_zero)
  obtain ⟨o,n,t,ha,ho,hb⟩ := hp _ (fun _ => rfl)
  let P := retract f D
  have hk (z : Col) (h : f z = 0) : P z = z := by simp [P,retract,h]
  have hS : S.H ∈ W := W.add_mem hs hD
  have h₁ := (same_phase ha hz).trans he
  obtain ⟨hr',ho',tmp,x,y,hx,hy,hc⟩ := realize_plan ha hl (fun z hz' => hk z (hz z hz'))
    hk hS (W.smul_mem _ (in_space ha hl hS)) (reset_one _ hr)
  have heq : trim P S = s := by
    change (⟨s.Y,s.H+D-f S.H • D⟩ : Sum) = _
    rw [he,one_smul,add_sub_cancel_right]
  have ht (r : Sum) (h : f r.H = 1) : turn f (trim P r) = P (reset f r) := by
    rw [turn_off,reset,h,one_smul]; rfl
    change f (r.H-f r.H • D) = 0; simp [hd]
  rw [← ht _ h₁,← ht _ he,heq] at hy
  rw [heq] at hx
  exact ⟨trim P r,o,n,t,W.sub_mem hr' (W.smul_mem _ hD),fun h => (hv h).elim,ho',
    ⟨tmp,x,y,hx,hy,hc⟩,ho,hb⟩

/-- At the last visible site take v = a = 1. Its preliminary column is
the negative of the suffix sum on the right, exactly the input needed to
restart the row operations on the invisible suffix. -/
theorem crossing {z : Col} (hz : z ∈ W) (hv : f z ≠ 0) (hs : s.H ∈ W)
    (h0 : f s.H = 0) (B : Columns) (i : ℕ) :
    ∃ r o, r.H ∈ W ∧ ready f r ∧ Held (reduce W f) o ∧ Joint f B i [z] r s o 1 ∧ o.length = 1 := by
  let r := step B i z s 1
  let u := entry z s 1 1
  have he : u = (-1:R) • s.H := ordinary_entry _ _ _ one_ne_zero
  have hu : u ∈ reduce W f := by rw [he]; exact ⟨W.smul_mem _ hs,by simp [h0]⟩
  have hr : ready f r := by simp [r,ready,phase,h0,hv]
  have hrow : Route (turn f r) [u] (turn f s) [u] 0 := by
    apply Route.restart (-1) (by decide)
    rw [he,smul_smul,neg_mul_neg,one_mul,one_smul,turn_off h0]
    exact .nil _
  refine ⟨r,[u],W.add_mem hs (W.smul_mem _ hz),hr,by simp [Held,hu],?_,rfl⟩
  refine ⟨_,_,_,Program.first (v := 1) (by exact one_ne_zero) (.start s),hrow,?_⟩
  simp [miss]; have := paid_le (s.Y i+1); omega


theorem paint_size {b t : ℕ} (h : Paint l b t) : t ≤ b ∧ b+t ≤ l.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem floor_price (h : Closed f B i l b price) (hw : GoodRow W f) :
    -(beta*b) ≤ price := by
  obtain ⟨D,_,hd⟩ := hw
  obtain ⟨r,_,hp⟩ := h ⟨0,D⟩ (by simp [ready,hd])
  obtain ⟨o,n,t,_,ho,hb⟩ := hp _ (fun _ => rfl)
  have he : (t:ℚ) ≤ b := by exact_mod_cast (paint_size ho).1
  unfold beta at *; linarith

theorem simple_site (B : Columns) (i : ℕ) {z : Col} (hz : z ∈ W) (hw : GoodRow W f)
    (hs : s.H ∈ W) :
    ∃ r o n, r.H ∈ W ∧ (ready f s ∨ f z ≠ 0 → ready f r) ∧ Held (reduce W f) o ∧
      Joint f B i [z] r s o n ∧ o.length = 1 ∧ n ≤ 1 := by
  have hc : Closed f B i [z] 1 1 := by
    intro t ht
    obtain ⟨v,hv,he⟩ : ∃ v : R, v ≠ 0 ∧ f t.H + v * f z ≠ 0 := by
      exact (show ∀ x y : R, x ≠ 0 → ∃ v : R, v ≠ 0 ∧ x+v*y ≠ 0 by decide) _ _ ht
    refine ⟨_,by rwa [ready,phase],((slot f B i z t v hv ht).weaken f B).mono f B ?_⟩
    exact_mod_cast paid_le _
  by_cases hh : ready f s ∨ f z = 0
  · obtain ⟨r,o,n,t,hr,hr',ho,hj,hp,hb⟩ := planned hc (by simp [Held,hz]) hw hs
      (by simpa using hh)
    have hlen : o.length = 1 := hj.length
    have he := (paint_size hp).2
    rw [show t = 0 by omega] at hb
    simp at hb
    exact ⟨r,o,n,hr,fun h => hr' (by tauto),ho,hj,hlen,hb⟩
  push Not at hh
  obtain ⟨r,o,hr,hr',ho,hj,hb⟩ := crossing hz hh.2 hs (by simpa [ready] using hh.1) B i
  exact ⟨r,o,1,hr,fun _ => hr',ho,hj,hb,le_rfl⟩

theorem simple_block (B : Columns) (i : ℕ) (hl : Held W l) (hw : GoodRow W f)
    (hs : s.H ∈ W) :
    ∃ r o n, r.H ∈ W ∧ (ready f s ∨ (∃ z ∈ l, f z ≠ 0) → ready f r) ∧ Held (reduce W f) o ∧
      Joint f B i l r s o n ∧ o.length = l.length ∧ n ≤ l.length := by
  induction l generalizing i with
  | nil => exact ⟨s,[],0,hs,by simp,by simp [Held],Joint.nil ..,rfl,le_rfl⟩
  | cons z l ih =>
    rw [held_cons] at hl
    obtain ⟨t,u,n,ht,ht',hu,hj,he,hn⟩ := ih (i+1) hl.2
    obtain ⟨r,v,m,hr,hr',hv,hj',he',hm⟩ := simple_site B i hl.1 hw ht
    refine ⟨r,v++u,m+n,hr,?_,held_append.mpr ⟨hv,hu⟩,hj'.append hj,by simp [he,he',add_comm],
      by simp; omega⟩
    rintro (hs'|⟨x,hx,hx'⟩)
    · exact hr' (.inl (ht' (.inl hs')))
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hr' (.inr hx')
    exact hr' (.inl (ht' (.inr ⟨_,hx,hx'⟩)))


end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
