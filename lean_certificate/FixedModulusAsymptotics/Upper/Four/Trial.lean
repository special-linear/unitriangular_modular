module

public import FixedModulusAsymptotics.Upper.Four.Four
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


abbrev Vec (d : ℕ) := Fin (d+1) → R

/-- q is the last isolated position, i the source, and p the end of the
three reserved positions. -/
structure Box (d : ℕ) where
  g : Unitriangular d 4
  q : Fin (d+1)
  i : Fin (d+1)
  p : Fin (d+1)
  qi : q.val+1 = i.val
  ip : i.val+2 = p.val
  fixed : Fixed i.val g

namespace Box
variable (s : Box d)

def len (j : I) : ℤ := j.val - (s.p.val : ℤ) - 1
def exc (j : I) (a : R) : ℤ := count (win s.p j (matrix s.g s.i)) a
def ht (j : I) (Y : Vec d) : ℤ := ((win s.q j Y).map bit).sum
def ht3 (j : I) (X Y Z : Vec d) := s.ht j (fun l => X l + Y l + Z l)

theorem qp : s.q < s.p := by have := s.qi; have := s.ip; omega
theorem head : Head s.g s.p 3 := fun _ h => s.fixed _ (by have := s.ip; omega)

theorem len_succ (e : Fin d) : s.len e.succ = s.len e.castSucc + 1 := by
  simp [len]; omega

theorem exc_succ (e : Fin d) (he : s.p < e.castSucc) (a : R) :
    s.exc e.succ a = special a (matrix s.g s.i e.castSucc) +
      s.exc e.castSucc (adv a (matrix s.g s.i e.castSucc)) := by
  simp [exc,win_end _ _ he,count_add]

theorem ht_dup (j : I) (Y : Vec d) : s.ht3 j Y Y Y = s.ht j Y := by
  simp [ht3,ht,win,List.map_ofFn,Function.comp_def,dup]

theorem ht_succ (e : Fin d) (he : s.p < e.castSucc) (X Y Z : Vec d) (a b c : R)
    (hv : bit (a+b+c) = 0) :
    s.ht3 e.succ X Y Z = s.ht3 e.castSucc (inc s.g e X a) (inc s.g e Y b) (inc s.g e Z c)
      + bit (X e.castSucc+Y e.castSucc+Z e.castSucc) := by
  simp only [ht3,ht,win_end _ _ (s.qp.trans he),List.map_append,List.map_singleton,
    List.sum_append,List.sum_singleton,Nat.cast_add]
  simp [win,List.map_ofFn,Function.comp_def,inc,shift _ _ _ a b c _ hv]

theorem mass (j : I) (hj : s.p < j) (Y : Vec d) :
    (((win s.q j Y).map (charge 1)).sum : ℤ) + s.ht j Y = 2*(s.len j + 3) := by
  have aux (l : List R) : (l.map (charge 1)).sum + (l.map bit).sum = 2*l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := image a; omega
  have h := aux (win s.q j Y)
  rw [win_length] at h
  have := s.qi
  have := s.ip
  unfold ht len
  omega

/-- D and P are the excess costs of the chosen suffix, scaled by 26.
A failed trial can be continued in every legal way. -/
structure Bad (j : I) (Y : Vec d) (D P : ℤ) : Prop where
  hj : s.p < j
  clean : Clean s.g s.p Y
  trial : ∀ V x n, Stage s.g s.q j Y 1 V x n →
    51*s.len j + 100000 < D + 26*(n + (((win s.q j x).map (charge 1)).sum : ℤ))
  pair : ∀ B, Run s.g s.p s.i j Y 1 1 (phase (Y s.i)).val (phase (Y s.i)).val B →
    102*s.len j + 100000 < P + 13*B

variable {s : Box d} {j : Fin (d+1)} {Y : Vec d} {D P : ℤ} {e : Fin d}

theorem Bad.stop (h : s.Bad j Y D P) : 26*s.ht j Y ≤ D + s.len j := by
  have t := h.trial 1 Y 0 ⟨trivialCost,.one,fun l hl =>
    h.clean _ (hl.trans s.qp.le) (s.fixed _ (by have := s.qi; omega)),
    fun _ _ => rfl,fun _ _ hh _ => by rwa [mul_one],fun _ => by simp⟩
  have := s.mass j h.hj Y
  omega

theorem Bad.last (h : s.Bad j Y D P) (hj : j.val = s.p.val + 1) :
    10000 ≤ P ∧ 0 ≤ D := by
  have t := h.pair _ (Run.init _ _ _ _ _ s.head hj _ _ _ h.clean _ _)
  have := h.stop
  have h0 : s.len j = 0 := by simp [len,hj]
  rw [h0,show 2*(3*budget 4 3) = 720 by decide] at t
  unfold ht at this
  omega

theorem Bad.step (h : s.Bad e.succ Y D P) (he : s.p < e.castSucc) (v : R) (l : ℕ)
    (hf : Flow 4 [(phase (Y s.i+v*matrix s.g s.i e.castSucc)).val] [(phase (Y s.i)).val]
      0 (matrix s.g s.i e.castSucc - (Y s.i + v*matrix s.g s.i e.castSucc)) l) :
    s.Bad e.castSucc (inc s.g e Y v)
      (D + 26*(col (Y e.castSucc) v : ℤ) - 51)
      (P + 26*((col (Y e.castSucc) v : ℤ)+l) - 102) := by
  refine ⟨he, clean_inc h.clean he v,?_,?_⟩
  · intro V x n hs
    obtain ⟨W,hw,_,hx⟩ := extend (i := s.q) le_rfl (s.qp.trans he) (by simp) hs 1
    have := h.trial _ _ _ hw
    rw [len_succ,hx,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at this
    unfold col
    omega
  intro B hr
  have hh := Run.add (i := s.i) (by have := s.ip; omega) he (by simp) hr
    (by simpa only [one_mul,inc] using hf) (by simpa only [one_mul,inc] using hf) 1
  have := h.pair _ hh
  rw [len_succ] at this
  unfold col
  omega

variable {a : R}

theorem Bad.same (h : s.Bad e.succ Y D P) (he : s.p < e.castSucc) (hy : phase (Y s.i) = a)
    (ha : a ≠ 0) (hr : adv a (matrix s.g s.i e.castSucc) = a) (v : R)
    (hv : v = 0 ∨ v = 1 ∧ special a (matrix s.g s.i e.castSucc) = 0) :
    ∃ D' P', s.Bad e.castSucc (inc s.g e Y v) D' P' ∧ phase (inc s.g e Y v s.i) = a ∧
      D' = D + 26*(col (Y e.castSucc) v : ℤ) - 51 ∧
      P' ≤ P + 26*((col (Y e.castSucc) v : ℤ)+1+special a (matrix s.g s.i e.castSucc)) - 102 := by
  subst a
  obtain ⟨hl,hh,hc⟩ := local_step _ _ _ (phase_ne _ ha) hr hv
  unfold row at hc
  exact ⟨_,_,h.step he v _ (flow hl),hh,rfl,by omega⟩

theorem Bad.switch (h : s.Bad e.succ Y D P) (he : s.p < e.castSucc) (hy : phase (Y s.i) = 2)
    (hr : adv 2 (matrix s.g s.i e.castSucc) ≠ 2) :
    ∃ Z D' P', s.Bad e.castSucc Z D' P' ∧ phase (Z s.i) = 1 ∧
      adv 2 (matrix s.g s.i e.castSucc) = 1 ∧ D' ≤ D + 27 ∧ P' ≤ P+80 := by
  obtain ⟨_,hh,ha,hl,hc,hd⟩ := change_phase (Y s.i) (matrix s.g s.i e.castSucc) (Y e.castSucc)
    (phase_ne _ (by rw [hy]; decide)) (by rwa [hy])
  rw [hy] at ha
  unfold row at hc
  exact ⟨_,_,_,h.step he 1 _ (flow hl),by simpa only [inc, one_mul] using hh,ha,by omega,by omega⟩

theorem Bad.zero (h : s.Bad e.succ Y D P) (he : s.p < e.castSucc) (hy : Y s.i = 0) :
    ∃ Z D' P', s.Bad e.castSucc Z D' P' ∧ phase (Z s.i) = adv 0 (matrix s.g s.i e.castSucc) ∧
      D' ≤ D + 27 ∧ P' ≤ P - 24 := by
  obtain ⟨hh,hc⟩ := zeros (matrix s.g s.i e.castSucc) (Y e.castSucc)
  refine ⟨_,_,_,h.step he 1 0 ?_,by simpa only [inc,hy] using hh,by omega,by omega⟩
  rw [hy,zero_add,one_mul,sub_self]
  exact .mark (Or.inl (by decide)) .stop

end Box

end Four

end Sweep

end UnitriangularModularDiameter.FixedModulus
