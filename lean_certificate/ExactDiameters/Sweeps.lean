module

public import ExactDiameters.Common.Columns
import Mathlib.Data.Finset.Max

/-!
# Exact last-column costs over the two smallest fields

From the first nonzero coordinate down to the last strict entry, charge one
for a nonzero and two for a zero. Thus a suffix of height h and support
size w costs 2h − w. The all-zero column costs zero.
-/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Sweep

open FixedModulus.Binary

set_option autoImplicit false

variable {d m : ℕ}

def charge (x : Fin d → ZMod m) (i : Fin d) : ℕ :=
  if x i ≠ 0 then 1 else if ∃ j ≤ i, x j ≠ 0 then 2 else 0

def cost (x : Fin d → ZMod m) : ℕ := ∑ i, charge x i

/-- At the bottom step the source is the fixed diagonal entry. -/
def below (x : Fin d → ZMod m) (i : Fin d) : ZMod m :=
  if h : i.val + 1 < d then x ⟨i.val + 1,h⟩ else 1

def move (x : Fin d → ZMod m) (i : Fin d) (s : ℤˣ) : Fin d → ZMod m :=
  fun j => if i = j then x i + ((s : ℤ) : ZMod m) * below x i else x j

theorem project_move (g : Unitriangular d m) (i : Fin d) (s : ℤˣ) :
    lastColumn (X i (s : ℤ) * g) = move (lastColumn g) i s := by
  have source : matrix g i.succ (Fin.last d) = below (lastColumn g) i := by
    unfold below
    split
    · rfl
    · rw [Fin.eq_last_of_not_lt (i := i.succ) (by rw [Fin.val_succ]; omega), matrix_diagonal]
  funext j
  unfold lastColumn move
  rw [row_update, source]
  by_cases h : i = j
  · subst j; simp; rfl
  · simp [h, Ne.symm h]

theorem undo (x : Fin d → ZMod m) (i : Fin d) (s : ℤˣ) :
    move (move x i s) i (-s) = x := by
  have stable : below (move x i s) i = below x i := by
    unfold below
    split
    · next h =>
      have hn : i ≠ (⟨i.val+1,h⟩ : Fin d) := by simp [Fin.ext_iff]
      simp [move, hn]
    · rfl
  funext j
  by_cases he : i = j
  · subst j
    simp [move, stable]
  · simp [move, he]

/-- If a move can change coordinate i, the next position is nonzero.
Hence charges farther down the column do not change. -/
theorem other_charge (x : Fin d → ZMod m) (i : Fin d) (s : ℤˣ)
    {r : Fin d} (hr : r ≠ i) : charge (move x i s) r = charge x r := by
  by_cases hz : below x i = 0
  · have he : move x i s = x := by
      funext j
      by_cases h : i = j
      · subst j; simp [move, hz]
      · simp [move,h]
    rw [he]
  have active : (∃ j ≤ r, move x i s j ≠ 0) ↔ ∃ j ≤ r, x j ≠ 0 := by
    rcases lt_or_gt_of_ne hr with h | h
    · exact exists_congr fun j => and_congr_right fun hj => by
        simp [move, (hj.trans_lt h).ne.symm]
    · have hlt : i.val + 1 < d := by omega
      let j : Fin d := ⟨i.val + 1,hlt⟩
      have hj : j ≤ r := h
      have hne : i ≠ j := by simp [j, Fin.ext_iff]
      have hsource : x j ≠ 0 := by simpa [below, hlt, j] using hz
      exact iff_of_true ⟨j,hj,by simpa [move, hne] using hsource⟩ ⟨j,hj,hsource⟩
  have he : move x i s r = x r := ite_eq_right hr.symm
  simp only [charge, he, active]

theorem change_cost (x : Fin d → ZMod m) (i : Fin d) (s : ℤˣ) :
    cost (move x i s) + charge x i = cost x + charge (move x i s) i := by
  unfold cost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (charge x) (Finset.mem_univ i)]
  have he : ∑ r ∈ Finset.univ.erase i, charge (move x i s) r =
      ∑ r ∈ Finset.univ.erase i, charge x r :=
    Finset.sum_congr rfl fun r hr => other_charge x i s (Finset.mem_erase.mp hr).1
  rw [he]
  omega

theorem step (x : Fin d → ZMod m) (i : Fin d) (s : ℤˣ) :
    cost (move x i s) ≤ cost x + 1 := by
  have hc := change_cost x i s
  by_cases hx : x i = 0
  · by_cases hy : move x i s i = 0
    · have he : move x i s = x := by
        funext j
        by_cases h : i = j
        · subst j; exact hy.trans hx.symm
        · exact ite_eq_right h
      rw [he]; omega
    · rw [show charge (move x i s) i = 1 by simp [charge,hy]] at hc
      omega
  · rw [show charge x i = 1 by simp [charge,hx]] at hc
    have hu : charge (move x i s) i ≤ 2 := by unfold charge; split_ifs <;> decide
    omega

private theorem cancel_sign (hm : m = 2 ∨ m = 3) (a b : ZMod m) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s : ℤˣ, a + ((s : ℤ) : ZMod m) * b = 0 := by
  have he : a + b = 0 ∨ a - b = 0 := by
    rcases hm with rfl | rfl <;> revert a b <;> decide
  rcases he with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨-1, by simpa [sub_eq_add_neg] using h⟩

/-- The first active position with a nonzero source either starts the support
or is a hole just above a nonzero entry. In both cases its charge drops by one. -/
theorem descend (hm : m = 2 ∨ m = 3) (x : Fin d → ZMod m) (hx : 0 < cost x) :
    ∃ (i : Fin d) (s : ℤˣ), cost (move x i s) + 1 = cost x := by
  have hnonempty : ∃ j, x j ≠ 0 := by
    by_contra! h
    simp [cost, charge, h] at hx
  obtain ⟨j,hj⟩ := hnonempty
  let S := Finset.univ.filter fun i => (∃ r ≤ i, x r ≠ 0) ∧ below x i ≠ 0
  have hs : S.Nonempty := by
    let l : Fin d := ⟨d-1,by have := j.isLt; omega⟩
    have hl : below x l = 1 := by simp [below,l,show ¬d-1+1 < d by omega]
    have h1 : (1 : ZMod m) ≠ 0 := by rcases hm with rfl | rfl <;> decide
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j,by simp [l,Fin.le_def]; omega,hj⟩,
      hl ▸ h1⟩⟩
  let i := S.min' hs
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp (S.min'_mem hs)
  change (∃ r ≤ i, x r ≠ 0) at ha
  change below x i ≠ 0 at hb
  by_cases hi : x i = 0
  · refine ⟨i,1,?_⟩
    have h := change_cost x i 1
    have hn : move x i 1 i ≠ 0 := by simpa [move,hi] using hb
    rw [show charge x i = 2 by simp [charge, hi, ha],
      show charge (move x i 1) i = 1 by simp [charge,hn]] at h
    omega
  · obtain ⟨s,hsign⟩ := cancel_sign hm (x i) (below x i) hi hb
    refine ⟨i,s,?_⟩
    have hz : ¬∃ r ≤ i, move x i s r ≠ 0 := by
      rintro ⟨r, hr, hn⟩
      rcases hr.eq_or_lt with rfl | hr
      · simp [move,hsign] at hn
      have hx' : x r ≠ 0 := by simpa [move, hr.ne.symm] using hn
      let p : Fin d := ⟨i.val - 1, by omega⟩
      have hp : below x p = x i := by
        have hval : p.val + 1 = i.val := by simp [p]; omega
        have hp' : p.val + 1 < d := by omega
        rw [below, dite_eq_left hp', show (⟨p.val+1,hp'⟩ : Fin d) = i from Fin.ext hval]
      have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨r, by simp [p, Fin.le_def]; omega, hx'⟩, by rw [hp]; exact hi⟩
      have hle : i ≤ p := S.min'_le p hmem
      simp only [p, Fin.le_def] at hle
      omega
    have h := change_cost x i s
    have h0 : move x i s i = 0 := by simp [move,hsign]
    rw [show charge x i = 1 by simp [charge,hi],
      show charge (move x i s) i = 0 by simp [charge,h0,hz]] at h
    omega

theorem table (hm : m = 2 ∨ m = 3) :
    DistanceTable (lastColumn (d := d) (m := m)) cost where
  start := by
    have h (i : Fin d) : lastColumn (1 : Unitriangular d m) i = 0 :=
      Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne
    simp [cost,charge,h]
  zero x hx := by
    funext i
    have bound : charge x i ≤ cost x :=
      Finset.single_le_sum (f := charge x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hz : x i = 0 := by
      by_contra hn
      simp [hx,charge,hn] at bound
    rw [hz]
    exact (Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne).symm
  step g i s := by rw [project_move]; exact step _ _ _
  descend x hx := by
    obtain ⟨i,s,h⟩ := descend hm x hx
    refine ⟨move x i s, h, fun g hg => ⟨i,-s,?_⟩⟩
    rw [project_move, hg, undo]

/-- The charge sum is attained, and no matrix with that column is closer. -/
theorem minimum (hm : m = 2 ∨ m = 3) (x : Fin d → ZMod m) :
    IsLeast {r | ∃ g : Unitriangular d m, lastColumn g = x ∧ wordLength g = r} (cost x) :=
  (table hm).minimum x

end UnitriangularModularDiameter.Exact.Sweep
