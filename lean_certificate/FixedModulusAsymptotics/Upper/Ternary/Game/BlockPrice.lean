module

public import FixedModulusAsymptotics.Upper.Ternary.Game.GameTriple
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

namespace Chain

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Conflict Pending.Graph

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {F G : Ω → Read} {Z : Columns}
  {j : ℕ} {r : List ℕ} {p q : ℚ} {P Q : Ω → ℚ → Prop}

variable {B : Columns} {l : List Col} {b : ℕ} {k : Depth} {first : Bool}


variable {a : List ℕ}

theorem claims (h : Tiles Z j l r b a first) (hb : Tri B) (hf : iid F G Z r) :
    ∃ k, Claim F G Z B j l r b first k ∧ Initial F G Z B j l r b := by
  induction h with
  | nil => exact ⟨4,done⟩
  | @zero j l r b a k h ih =>
    obtain ⟨t,ha,hi⟩ := ih hf
    exact ⟨t,skip (fun i hh => (h.range.1 i hh).1) hb ha hi⟩
  | @one j l r b a h ih =>
    obtain ⟨t,ha,hi⟩ := ih hf.tail
    exact ⟨bump t,single_step hf (fun hh => (lt_irrefl j) (h.range.1 j hh).1) hb ha hi⟩
  | @pair j l r b a k u hu h ih =>
    obtain ⟨t,ha,hi⟩ := ih hf.tail
    obtain ⟨v,hv,rfl⟩ := hu
    exact ⟨0,pair_step hf (fun hh => by have := (h.range.1 j hh).1; omega) hb ha hi hv⟩
  | @triple j l r b a k u hu h ih =>
    obtain ⟨t,ha,hi⟩ := ih hf.tail.tail
    obtain ⟨v,hv,rfl⟩ := hu
    exact ⟨1,triple_step hf (by
      simp only [List.mem_cons]; rintro (hh|hh)
      · omega
      have := (h.range.1 j hh).1; omega)
      (fun hh => by have := (h.range.1 _ hh).1; omega) hb ha hi hv⟩

def gain (f : Read) (l : List Col) : ℚ := (l.map (fun z => (nz (f z) : ℚ))).sum

theorem gain_single (hf : iid F G Z (j::r)) :
    avg (fun w => (nz (F w (Z j)):ℚ)) = 2/3 := by
  obtain ⟨e,he,_⟩ := hf.1 j (by simp)
  have hh := avg_cycle (fun _ : Ω => ()) (fun w => F w (Z j)) (fun _ x => (nz x : ℚ))
    e (fun _ => rfl) he
  rw [hh,avg_const]
  norm_num [mean3,nz,show (1:R) ≠ 0 by decide,show (-1:R) ≠ 0 by decide]

theorem gain_mean (h : Tiles Z j l r b a first) (hf : iid F G Z r) :
    avg (fun w => gain (F w) l) = 2/3*(r.length+(b:ℚ)) := by
  have he (z : Col) (l : List Col) :
      avg (fun w => gain (F w) (z::l)) =
      avg (fun w => (nz (F w z):ℚ)) + avg (fun w => gain (F w) l) := by
    simp [gain,avg_add]
  have hd {z u : Col} (h : Same z u) :
      avg (fun w => (nz (F w u):ℚ)) = avg (fun w => (nz (F w z):ℚ)) := by
    obtain ⟨v,hv,rfl⟩ := h; simp [nz,hv]
  induction h with
  | nil => simp [gain,avg_const]
  | zero _ ih => rw [he,ih hf]; simp [nz,avg_const]
  | one _ ih => rw [he,ih hf.tail,gain_single hf,List.length_cons,Nat.cast_succ]; ring
  | pair hu _ ih =>
    rw [he,he,hd hu,ih hf.tail,gain_single hf,List.length_cons,Nat.cast_succ,Nat.cast_succ]
    ring
  | triple hu _ ih =>
    rw [he,he,he,hd hu,ih hf.tail.tail,gain_single hf,gain_single hf.tail]
    simp only [List.length_cons,Nat.cast_succ]; ring

/-- Expected block cost of a direct sweep followed by a paired sweep
under independent projections. The direct word can be chosen for any
incoming normalized column. -/
theorem DP (h : Tiles Z j l r b a first) (hb : Tri B) (hf : iid F G Z r) :
    ∃ price : Ω → ℚ,
      (∀ w u U, Above U j → Finished (F w) (G w) B j u U l r.length (price w)) ∧
      avg (fun w => price w - gain (F w) l) + beta*b ≤
        10-992/3125*r.length-431/1000*b := by
  obtain ⟨k,_,hi⟩ := claims h hb hf
  obtain ⟨p,_,hp,hw⟩ := hi (i := j) (s := []) (n := 0) (h := 0) rfl
  refine ⟨p,?_,?_⟩
  · intro w u U hU
    simpa using hw w u U 0 (start _ _ _ _ _ _ hU)
  rw [avg_sub,gain_mean h hf]
  have h2 : pad r ≤ 2 := by unfold pad; split <;> norm_num
  unfold balance X Y at hp; linarith

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
