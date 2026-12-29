module

public import FixedModulusAsymptotics.Upper.Four.Parity
public import FixedModulusAsymptotics.Upper.Windows.Finish
import FixedModulusAsymptotics.Upper.Schedules.PathBound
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


variable {g : Unitriangular d 4} {p i j : Fin (d+1)}

theorem take_row (hi : i.val + 2 = p.val) (hj : p < j) (hf : Fixed i.val g)
    {t b n : ℕ} (ht : t ≤ 1) (hg : Tail (j.val-t) g)
    (hw : Chain 4 1 [b] (rowList p j (matrix g i) t) n) :
    ∃ H : G, Tail (j.val-t) H ∧ Fixed (i.val+1) H ∧
      ∀ l, Cost H l → Cost g (l+n+728) := by
  obtain ⟨r,rfl⟩ : ∃ r : Fin d, r.succ = p :=
    ⟨⟨p.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
  simp at hi
  obtain ⟨H,hh,hi',ha,hc⟩ := clear g r i j 3 t b n (by simp [Fin.lt_def]; omega)
    (by omega) hj ht hg hw
  refine ⟨H,hh,?_,hc⟩
  intro a h
  by_cases e : a = i
  · rwa [e]
  exact ha _ (by simp [Fin.lt_def]; omega) e (hf _ (by omega))

theorem empty_walk (p j : I) :
    Walk (win p j ((1 : SquareMatrix d 4) p)) 0 0 := by
  have hw : win p j ((1 : SquareMatrix d 4) p) = win p j (fun _ => (0:R)) :=
    win_eq fun _ hl _ => Matrix.one_apply_ne hl.ne
  rw [hw]
  suffices ∀ n : ℕ, Walk (List.replicate n (0:R)) 0 0 from by simpa [win] using this (j.val-p.val-1)
  intro n
  induction n with
  | zero => exact ⟨0,fun _ _ h => by simpa⟩
  | succ n ih =>
    rw [List.replicate_succ']
    exact ih.add (.mark (.inl (by decide)) .stop)

/-- A column-only trial is a sweep with a zero-cost walk on the
already isolated row q. -/
theorem column_only (s : Box d) (hj : s.p < j) (ht : Tail j.val s.g)
    {V : Unitriangular d 4} {x : Vec d} {n : ℕ} (hs : Stage s.g s.q j (C s.g j) 1 V x n) :
    ∃ (H : G) (l : ℕ), Tail (j.val-1) H ∧ Fixed s.i.val H ∧
      l ≤ n + ((win s.q j x).map (charge 1)).sum + 8 ∧
      ∀ k, Cost H k → Cost s.g (k+l) := by
  have hq := s.qp.trans hj
  have he := s.fixed s.q (by have := s.qi; omega)
  have he' := hs.same s.q le_rfl he (clean_last _ _ _ hq _ le_rfl he)
  have hw : Walk (win s.q j (matrix (s.g*V) s.q)) 0 0 := by rw [he']; exact empty_walk _ _
  have hr : Run s.g s.q s.q j (C s.g j) 1 1 0 0
      (2*(n+((win s.q j x).map (charge 1)).sum)) := ⟨V,x,n,0,0,hs,hw,hw,by omega⟩
  obtain ⟨H,l,t,b,ht',hf,_,hh,hc⟩ := hr.finish le_rfl hq ht (by decide)
  exact ⟨H,l,ht',fun a ha => hf a (by have := s.qi; omega) (s.fixed a ha),by omega,hc⟩

def Step (g : G) (a : ℕ) (j : I) : Prop :=
  ∃ (H : G) (n b : ℕ) (k : I), 0 < b ∧ b < j.val-a ∧ j.val-a-b ≤ 2 ∧ b < k.val ∧
    Fixed (k.val-b) H ∧ Tail k.val H ∧
    26*n ≤ 51*(j.val-a)*(j.val-a-b)+130000 ∧
    ∀ l, Cost H l → Cost g (l+n)

theorem advance (s : Box d) (hj : s.p < j) (ht : Tail j.val s.g) : Step s.g s.i.val j := by
  have hi := s.ip
  have hq := s.qi
  let k : I := ⟨j.val-1,by omega⟩
  have hk : k.val = j.val-1 := rfl
  by_cases hc : ∃ V x n, Stage s.g s.q j (C s.g j) 1 V x n ∧
      26*(n + (((win s.q j x).map (charge 1)).sum : ℤ)) ≤ 51*s.len j + 100000
  · obtain ⟨V,x,n,h,hc⟩ := hc
    obtain ⟨H,l,ht',hf,hl,hr⟩ := column_only s hj ht h
    refine ⟨H,l,k.val-s.i.val,k,by omega,by omega,by omega,by omega,?_,ht',?_,hr⟩
    · rwa [show k.val-(k.val-s.i.val) = s.i.val by omega]
    rw [show j.val-s.i.val-(k.val-s.i.val) = 1 by omega,mul_one]
    unfold Box.len at hc
    omega
  by_cases hp : ∃ B, Run s.g s.p s.i j (C s.g j) 1 1 (phase (C s.g j s.i)).val
      (phase (C s.g j s.i)).val B ∧ 13*(B:ℤ) ≤ 102*s.len j+100000
  · obtain ⟨B,h,hp⟩ := hp
    obtain ⟨H,z,t,b,ht',hf,hw,hb,hr⟩ := h.finish (by omega) hj ht (by decide)
    obtain ⟨H',ht'',hf',hr'⟩ := take_row hi hj (g := H)
      (fun a ha => hf a (by omega) (s.fixed a ha)) (t := 1) le_rfl ht' hw
    refine ⟨H',t+728+z,k.val-(s.i.val+1),k,by omega,by omega,by omega,by omega,?_,ht'',?_,?_⟩
    · rwa [show k.val-(k.val-(s.i.val+1)) = s.i.val+1 by omega]
    · rw [show j.val-s.i.val-(k.val-(s.i.val+1)) = 2 by omega]
      unfold Box.len at hp
      omega
    intro l hl
    simpa only [add_assoc] using hr _ (hr' _ hl)
  have h : s.Bad j (C s.g j) 0 0 := by
    refine ⟨hj,clean_last _ _ _ hj,fun V x n h => ?_,fun B h => ?_⟩
    · rw [zero_add]; exact lt_of_not_ge fun h' => hc ⟨_,_,_,h,h'⟩
    rw [zero_add]; exact lt_of_not_ge fun h' => hp ⟨_,h,h'⟩
  have hh := Box.combine h
  obtain ⟨n,b,hb,hn⟩ := single (win s.p j (matrix s.g s.i)) (matrix s.g s.i j)
  obtain ⟨H,ht',hf,hr⟩ := take_row hi hj s.fixed (t := 0) (by decide) ht hb
  refine ⟨H,n+728,j.val-(s.i.val+1),j,by omega,by omega,by omega,by omega,?_,ht',?_,?_⟩
  · rwa [show j.val-(j.val-(s.i.val+1)) = s.i.val+1 by omega]
  · rw [show j.val-s.i.val-(j.val-(s.i.val+1)) = 1 by omega,mul_one]
    rw [win_length] at hn
    unfold Box.len Box.exc C at hh
    omega
  intro l hl
  simpa only [add_assoc] using hr l hl

private theorem bill {c b n l : ℕ} (h : b < c) (h2 : c-b ≤ 2)
    (hn : 26*n ≤ 51*c*(c-b)+130000)
    (hl : 52*l ≤ 51*b^2+261000*b) : 52*(l+n) ≤ 51*c^2+261000*c := by
  obtain ⟨e,he⟩ : ∃ e, c = b+e := ⟨c-b,by omega⟩
  subst c
  rw [Nat.add_sub_cancel_left] at hn h2
  rcases (show e = 1 ∨ e = 2 by omega) with rfl|rfl <;> linarith

theorem reduce (c : ℕ) (j : I) (hc : c < j.val) (g : G) (hf : Fixed (j.val-c) g)
    (ht : Tail j.val g) :
    ∃ n, Cost g n ∧ 52*n ≤ 51*c^2 + 261000*c := by
  induction c using Nat.strong_induction_on generalizing g j with
  | ind c ih =>
    by_cases h : c ≤ 2
    · obtain ⟨n,hn,hh⟩ := Window.short j 3 c (by omega) hc.le g hf ht
      rw [show 3*budget 4 3 = 360 by decide] at hh
      exact ⟨n,hn,by omega⟩
    let s : Box d := ⟨g,⟨j.val-c-1,by omega⟩,⟨j.val-c,by omega⟩,
      ⟨j.val-c+2,by omega⟩,by simp; omega,by simp,hf⟩
    have hh := advance s (j := j) (by simp [s,Fin.lt_def]; omega) ht
    change Step g (j.val-c) j at hh
    unfold Step at hh
    rw [show j.val-(j.val-c) = c by omega] at hh
    obtain ⟨H,n,b,k,_,hb,h2,hk,hf',ht',hn,hr⟩ := hh
    obtain ⟨l,hl,hh⟩ := ih b hb k hk H hf' ht'
    exact ⟨_,hr _ hl,bill hb h2 hn hh⟩

/-- The first direct row pays for the isolated row used by column-only
trials. This contributes only to the linear error. -/
theorem upper : upperCoefficient 4 ≤ 51 / 52 := by
  refine (of_cost (m := 4) (a := 52) (b := 51) 300000 (by decide) ?_).trans_eq (by norm_num)
  intro d g
  let j : Fin (d+1) := Fin.last d
  have hj : j.val = d := rfl
  have ht : Tail j.val g := by intro l hl; omega
  by_cases hd : d ≤ 2
  · obtain ⟨n,hn,hh⟩ := Window.short j 3 d (by omega) hj.ge g (by intro l hl; omega) ht
    rw [show 3*budget 4 3 = 360 by decide] at hh
    exact ⟨n,hn,by omega⟩
  let p : Fin (d+1) := ⟨2,by omega⟩
  let i : Fin (d+1) := ⟨0,by omega⟩
  have hi : i.val = 0 := rfl
  obtain ⟨n,b,hb,hn⟩ := single (win p j (matrix g i)) (matrix g i j)
  obtain ⟨H,ht',hf,hr⟩ := take_row (i := i) (p := p) rfl (j := j) (by simp [p,j,Fin.lt_def]; omega)
    (g := g) (by intro a ha; omega) (t := 0) (by decide) ht hb
  obtain ⟨l,hl,hh⟩ := reduce (d-1) j (by omega) H
    (by rwa [show j.val-(d-1) = i.val+1 by omega]) ht'
  rw [win_length] at hn
  have hsq := Nat.pow_le_pow_left (Nat.sub_le d 1) 2
  exact ⟨_,hr l hl,by omega⟩

end Four

end Sweep

end UnitriangularModularDiameter.FixedModulus
