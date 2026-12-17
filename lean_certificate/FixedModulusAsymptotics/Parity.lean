module

public import FixedModulusAsymptotics.Trial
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

namespace Sweep

open Binary Finset

variable {d : ℕ}

local notation "I" => Fin (d+1)

local notation "G" => Unitriangular d 4

open Paths

namespace Four


namespace Box

variable {s : Box d} {j : Fin (d+1)} {X Y Z : Vec d} {A B C P Q T : ℤ} {e : Fin d}

theorem ht_le (s : Box d) (hj : s.p < j) (Y : Vec d) : s.ht j Y ≤ s.len j + 3 := by
  have aux (l : List R) : (l.map bit).sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,bit] at *; omega
  have h := aux (win s.q j Y)
  rw [win_length] at h
  have := s.qi
  have := s.ip
  unfold ht len
  omega

theorem pick (x y z : R) (k : ℕ) :
    ∃ a b c : R, (a = 0 ∨ a = 1 ∧ k = 0) ∧ (b = 0 ∨ b = 1 ∧ k = 0) ∧
      (c = 0 ∨ c = 1 ∧ k = 0) ∧ bit (a+b+c) = 0 ∧
      col x a + col y b + col z c ≤ 8 + bit (x+y+z) + 4*k := by
  by_cases hk : k = 0
  · simpa [hk] using three x y z
  exact ⟨0,0,0,Or.inl rfl,Or.inl rfl,Or.inl rfl,by decide,by
    have := forced x; have := forced y; have := forced z; omega⟩

/-- M4.1 in one step of the three parallel scans. In an unchanged phase
the sum of the three input parities is even, preserving the offset. -/
theorem parallel {a : R} (ha : a ≠ 0) (he : s.p < e.castSucc)
    (hr : adv a (matrix s.g s.i e.castSucc) = a)
    (hX : s.Bad e.succ X A P) (hY : s.Bad e.succ Y B Q) (hZ : s.Bad e.succ Z C T)
    (hx : phase (X s.i) = a) (hy : phase (Y s.i) = a) (hz : phase (Z s.i) = a) :
    ∃ X' Y' Z' A' B' C' P' Q' T',
      s.Bad e.castSucc X' A' P' ∧ s.Bad e.castSucc Y' B' Q' ∧ s.Bad e.castSucc Z' C' T' ∧
      phase (X' s.i) = a ∧ phase (Y' s.i) = a ∧ phase (Z' s.i) = a ∧
      P'+Q'+T' ≤ P+Q+T - 20 + 26*(s.ht3 e.succ X Y Z - s.ht3 e.castSucc X' Y' Z') +
        182*(s.exc e.succ a - s.exc e.castSucc a) ∧
      A'+B'+C' ≤ A+B+C + 55 + 26*(s.ht3 e.succ X Y Z - s.ht3 e.castSucc X' Y' Z') +
        104*(s.exc e.succ a - s.exc e.castSucc a) := by
  obtain ⟨u,v,w,hu,hv,hw,hh,hc⟩ := pick (X e.castSucc) (Y e.castSucc) (Z e.castSucc)
    (special a (matrix s.g s.i e.castSucc))
  obtain ⟨A',P',hX',hx',hA,hP⟩ := hX.same he hx ha hr u hu
  obtain ⟨B',Q',hY',hy',hB,hQ⟩ := hY.same he hy ha hr v hv
  obtain ⟨C',T',hZ',hz',hC,hT⟩ := hZ.same he hz ha hr w hw
  refine ⟨_,_,_,_,_,_,_,_,_,hX',hY',hZ',hx',hy',hz',?_⟩
  rw [ht_succ _ _ he _ _ _ u v w hh,exc_succ _ _ he,hr]
  omega

theorem odd_three (hX : s.Bad j X A P) (hY : s.Bad j Y B Q) (hZ : s.Bad j Z C T)
    (hx : phase (X s.i) = 1) (hy : phase (Y s.i) = 1) (hz : phase (Z s.i) = 1) :
    20*s.len j - 26*s.ht3 j X Y Z - 182*s.exc j 1 + 30000 ≤ P+Q+T := by
  induction j using Fin.induction generalizing X Y Z A B C P Q T with
  | zero => have := hX.hj; simp at this
  | succ e ih =>
    by_cases he : s.p < e.castSucc
    · obtain ⟨_,_,_,_,_,_,_,_,_,h1,h2,h3,k1,k2,k3,hp,_⟩ :=
        parallel (by decide : (1:R) ≠ 0) he (by simp [adv]) hX hY hZ hx hy hz
      have := ih h1 h2 h3 k1 k2 k3
      rw [len_succ]
      omega
    have hl := hX.hj
    have hj : e.succ.val = s.p.val + 1 := by simp [Fin.lt_def] at he hl ⊢; omega
    have := hX.last hj
    have := hY.last hj
    have := hZ.last hj
    have h0 : s.len e.succ = 0 := by rw [len,hj]; omega
    unfold exc ht3 ht
    omega

/-- Combine the offset and coarse estimates in the odd interval. -/
theorem odd_one (h : s.Bad j X A P) (hx : phase (X s.i) = 1) :
    15*s.len j - 338*s.exc j 1 + 10000 ≤ 5*P+A := by
  have hh := odd_three h h h hx hx hx
  rw [ht_dup] at hh
  have := s.ht_le h.hj X
  have := h.stop
  unfold exc at *
  omega

theorem middle_three (hX : s.Bad j X A P) (hY : s.Bad j Y B Q) (hZ : s.Bad j Z C T)
    (hx : phase (X s.i) = 2) (hy : phase (Y s.i) = 2) (hz : phase (Z s.i) = 2) :
    45*s.len j - 156*s.ht3 j X Y Z - 1014*s.exc j 2 + 3000 ≤ 5*(P+Q+T)+(A+B+C) := by
  induction j using Fin.induction generalizing X Y Z A B C P Q T with
  | zero => have := hX.hj; simp at this
  | succ e ih =>
    by_cases he : s.p < e.castSucc
    · by_cases hr : adv 2 (matrix s.g s.i e.castSucc) = 2
      · obtain ⟨_,_,_,_,_,_,_,_,_,h1,h2,h3,k1,k2,k3,hp,hd⟩ :=
          parallel (by decide : (2:R) ≠ 0) he hr hX hY hZ hx hy hz
        have := ih h1 h2 h3 k1 k2 k3
        rw [len_succ]
        omega
      obtain ⟨_,_,_,h1,k1,ha,d1,p1⟩ := hX.switch he hx hr
      obtain ⟨_,_,_,h2,k2,_,d2,p2⟩ := hY.switch he hy hr
      obtain ⟨_,_,_,h3,k3,_,d3,p3⟩ := hZ.switch he hz hr
      have := odd_one h1 k1
      have := odd_one h2 k2
      have := odd_one h3 k3
      rw [len_succ,exc_succ _ _ he,ha]
      unfold ht3 ht
      omega
    have hl := hX.hj
    have hj : e.succ.val = s.p.val + 1 := by simp [Fin.lt_def] at he hl ⊢; omega
    have := hX.last hj
    have := hY.last hj
    have := hZ.last hj
    have h0 : s.len e.succ = 0 := by rw [len,hj]; omega
    unfold exc ht3 ht
    omega

theorem nonzero (h : s.Bad j X A P) (hx : X s.i ≠ 0) :
    13*s.len j - 338*s.exc j (phase (X s.i)) + 1000 ≤ 5*P+3*A := by
  have hh := h.stop
  rcases phase_cases (X s.i) with ho|ht|hz
  · rw [ho]
    have := odd_one h ho
    unfold ht at hh
    omega
  · rw [ht]
    have h3 := middle_three h h h ht ht ht
    rw [ht_dup] at h3
    omega
  contradiction

/-- M4.2. The suffix of zeros costs at most three per position in the
paired trial. Each single or paired failure forces extra direct savings. -/
theorem combine (h : s.Bad j X A P) :
    13*s.len j - 338*s.exc j (phase (X s.i)) + 1 ≤ 5*P+3*A := by
  induction j using Fin.induction generalizing X A P with
  | zero => have := h.hj; simp at this
  | succ e ih =>
    by_cases hx : X s.i = 0
    · by_cases he : s.p < e.castSucc
      · obtain ⟨Z,D',P',h',hz,hd,hp⟩ := h.zero he hx
        have := ih h'
        rw [hx,show phase 0 = 0 by decide,len_succ,exc_succ _ _ he,← hz]
        omega
      have hl := h.hj
      have hj : e.succ.val = s.p.val + 1 := by simp [Fin.lt_def] at he hl ⊢; omega
      have := h.last hj
      have h0 : s.len e.succ = 0 := by rw [len,hj]; omega
      unfold exc
      omega
    have := nonzero h hx
    omega

end Box

end Four

end Sweep

end UnitriangularModularDiameter.FixedModulus
