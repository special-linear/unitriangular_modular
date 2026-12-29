module

public import FixedModulusAsymptotics.Lower.Operators.IntervalNorm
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

namespace Traces

namespace Path

open Finset

noncomputable section

set_option maxHeartbeats 600000


variable {l : Row} {n c : ℕ}

theorem put_perm (c j : ℕ) (l : Row) : (put j c l).Perm (c::l) := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    cases l with
    | nil => rfl
    | cons a l => exact ((ih l).cons a).trans (.swap c a l)

theorem put_erase (hc : c ∈ l) : put (l.idxOf c) c (l.erase c) = l := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    by_cases h : a = c
    · subst a; simp [put]
    simp [h,put,ih ((List.mem_cons.mp hc).resolve_left (Ne.symm h))]

theorem index_put (hc : c ∉ l) (j : ℕ) (hj : j ≤ l.length) :
    (put j c l).idxOf c = j ∧ (put j c l).erase c = l := by
  induction j generalizing l with
  | zero => simp [put]
  | succ j ih =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      simp at hc hj
      have hh := ih hc.2 hj
      simp [put,Ne.symm hc.1,hh]

theorem sum_blocks (h : V) (hl : l.length = n) (hc : c ∉ l) :
    ∑ k ∈ orbit (c::l), h k =
      ∑ j ∈ range (n+1), ∑ v ∈ orbit l, h (put j c v) := by
  rw [← sum_product']
  apply sum_bij' (fun k _ => (k.idxOf c,k.erase c)) (fun u _ => put u.1 c u.2)
  · intro k hk
    have hh := mem_orbit.mp hk
    have he := hh.erase c
    rw [List.erase_cons_head] at he
    exact mem_product.mpr ⟨mem_range.mpr
      (by rw [← hl,← List.length_cons (a := c),← hh.length_eq]
          exact List.idxOf_lt_length_iff.mpr (hh.mem_iff.mpr (by simp))),mem_orbit.mpr he⟩
  · rintro ⟨j,v⟩ hv
    exact mem_orbit.mpr ((put_perm c j v).trans
      ((mem_orbit.mp (mem_product.mp hv).2).cons c))
  · intro k hk
    exact put_erase ((mem_orbit.mp hk).mem_iff.mpr (by simp))
  · rintro ⟨j,v⟩ hv
    obtain ⟨hj,hh⟩ := mem_product.mp hv
    have he := mem_orbit.mp hh
    have hi := index_put (c := c) (l := v) (by rwa [he.mem_iff]) j
      (by rw [he.length_eq,hl]; exact Nat.le_of_lt_succ (mem_range.mp hj))
    exact Prod.ext hi.1 hi.2
  intro k hk
  exact congrArg h (put_erase ((mem_orbit.mp hk).mem_iff.mpr (by simp))).symm

theorem amp_blocks (f : V) (hl : l.length = n) (hc : c ∉ l) :
    amp (c::l) f ^ 2 = ∑ j ∈ range (n+1), amp l (pick c j f)^2 := by
  simp only [amp_sq,dot]
  exact sum_blocks (fun k => f k * f k) hl hc

theorem largest (hl : l.length = n+1) (hd : l.Nodup) :
    ∃ c v, v.length = n ∧ Small c v ∧ v.Nodup ∧ l.Perm (c::v) := by
  have hn : l.toFinset.Nonempty := by
    cases l with
    | nil => simp at hl
    | cons a l => exact ⟨a,by simp⟩
  let c := l.toFinset.max' hn
  have he := List.perm_cons_erase (List.mem_toFinset.mp (max'_mem l.toFinset hn))
  have hh := List.nodup_cons.mp (he.nodup_iff.mp hd)
  refine ⟨c,l.erase c,by simpa [hl] using he.length_eq.symm,?_,hh.2,he⟩
  intro a ha
  have hh' := he.mem_iff.mpr (List.mem_cons_of_mem _ ha)
  exact lt_of_le_of_ne (le_max' _ _ (List.mem_toFinset.mpr hh')) (by
    rintro rfl
    exact hh.1 ha)

theorem Small.notMem (h : Small c l) : c ∉ l := fun he => (lt_irrefl _) (h c he)

theorem orbit_perm {k : Row} (h : k.Perm l) : orbit k = orbit l := by
  ext u
  simp only [mem_orbit]
  exact ⟨fun g => g.trans h,fun g => g.trans h.symm⟩

end

end Path

end Traces

end UnitriangularModularDiameter.FixedModulus
