module

public import FixedModulusAsymptotics.Upper.Ternary.Pending.Promotion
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

namespace Pending

open Finset

set_option maxHeartbeats 1000000

open Sweep.Three

variable {ι : Type} [LinearOrder ι]


structure Graph (ι : Type) [LinearOrder ι] where
  coeff : ι → ι → R
  adj : ι → ι → Bool
  apart : ∀ {i j k}, i < j → j < k → adj i k = false

structure Last (ι : Type) where
  loc : ι
  r : R
  nz : r ≠ 0
  old : List ι

abbrev Queue (ι : Type) := Option (Last ι)

def before (q : Queue ι) (i : ι) := ∀ j, q = some j → j.loc < i

namespace Graph

variable (g : Graph ι)

def clear (p : Last ι) (j : ι) : Bool :=
  !g.adj p.loc j && p.old.all (fun i => decide (g.coeff i j = 0))

def mark (p : Last ι) (j : ι) :=
  if g.clear p j then
    if g.coeff p.loc j = 0 then Mark.free else Mark.neighbor
  else Mark.blocked

def flags (l : List ι) : Queue ι → State
  | none => State.empty
  | some p => .waiting (l.map (g.mark p))

def keep (p : Last ι) (j : ι) (y : R) :=
  g.clear p j && decide (y + p.r*g.coeff p.loc j = 0)

def next (j : ι) (q : Queue ι) (y : R) : Queue ι :=
  if hy : y = 0 then q else
  match q with
  | none => some ⟨j,y,hy,[]⟩
  | some p => if g.keep p j y then some ⟨j,y,hy,p.loc::p.old⟩ else none

def score (j : ι) (q : Queue ι) (y : R) : ℚ :=
  if y = 0 then 0 else
    match q with
    | none => 0
    | some p => if g.keep p j y then 0 else 1

def adjacent (j : ι) : Queue ι → ℚ
  | none => 0
  | some p => ind (g.adj p.loc j)

def back (j : ι) (q : Queue ι) (y : R) : ℚ := if y = 0 then g.adjacent j q else 0

def linked (j : ι) (l : List ι) : ℚ :=
  match l with
  | [] => 0
  | k::_ => ind (g.adj j k)

def fresh (l : List ι) (j : ι) : Queue ι → ℚ
  | none => g.linked j l
  | some _ => 0

def mean3 (f : R → ℚ) := (f 0 + f 1 + f (-1))/3

theorem inserted (p : Last ι) (j : ι) (x : R) (hx : x ≠ 0)
    (hj : p.loc < j) (l : List ι) (hl : ∀ k ∈ l, j < k) :
    allowance (l.map (g.mark ⟨j,x,hx,p.loc::p.old⟩)) ≤ available (l.map (g.mark p)) := by
  let q : Last ι := ⟨j,x,hx,p.loc::p.old⟩
  induction l with
  | nil => simp [allowance,available]
  | cons k l ih =>
    have hh := ih (fun i hi => hl _ (List.mem_cons_of_mem k hi))
    have hg : g.mark q k ≠ Mark.blocked → g.mark p k = Mark.free := by
      have ha := g.apart hj (hl k (by simp))
      simp [mark,clear,q,ha]
      split_ifs <;> simp_all
    rw [List.map_cons,List.map_cons]
    have he := (G_range l.length).1
    change allowance (g.mark q k::_) ≤ _
    cases hq : g.mark q k <;> cases hp : g.mark p k <;>
      simp only [hq,hp,ne_eq,not_true_eq_false,not_false_eq_true,
        reduceCtorEq,imp_false,true_implies,false_implies] at hg <;>
      simp only [allowance,available,List.length_map] <;> linarith

def bonus (l : List ι) (q : Queue ι) := reward l.length (g.flags l q)

def present (q : Queue ι) : ℚ := ind q.isSome

theorem keep_info (p : Last ι) (j : ι) (x : R) (hx : x ≠ 0) (hk : g.keep p j x = true) :
    g.mark p j = .neighbor ∧ g.keep p j (-x) = false := by
  obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp hk
  have hh := of_decide_eq_true he
  have hp : g.coeff p.loc j ≠ 0 := by
    intro hn
    simp [hn,hx] at hh
  have h2 : -x + p.r*g.coeff p.loc j ≠ 0 := by
    have hu : ∀ x y : R, x ≠ 0 → x+y=0 → -x+y ≠ 0 := by decide
    exact hu _ _ hx hh
  simp [mark,keep,hl,hp,h2]

theorem fresh_value (j : ι) (x : R) (hx : x ≠ 0) (l : List ι) :
    P l.length + 4/27*g.linked j l ≤ value (l.map (g.mark ⟨j,x,hx,[]⟩)) := by
  cases l with
  | nil => simp [P,value,linked,loss,C]
  | cons k l =>
    cases he : g.adj j k with
    | false =>
      simpa only [linked,he,ind,Bool.false_eq_true,ite_false,List.length_map,mul_zero,
        add_zero] using value_ge ((k::l).map (g.mark ⟨j,x,hx,[]⟩))
    | true =>
      have hh : g.mark ⟨j,x,hx,[]⟩ k = .blocked := by simp [mark,clear,he]
      simpa [linked,he,ind,hh] using value_adjacent (l.map (g.mark ⟨j,x,hx,[]⟩))

theorem step (l : List ι) (j : ι) (q : Queue ι) (hj : before q j)
    (hl : ∀ k ∈ l, j < k) :
    g.bonus (j::l) q + 8/81*g.fresh l j q ≤
      mean3 (fun x => g.score j q x + g.bonus l (g.next j q x)) ∧
    mean3 (fun x => present (g.next j q x)) ≤ 2/3 := by
  have h1 : (1:R) ≠ 0 := by decide
  have h2 : (-1:R) ≠ 0 := by decide
  cases q with
  | none =>
    have hh := g.fresh_value j 1 h1 l
    have ht := g.fresh_value j (-1) h2 l
    simp only [bonus,flags,reward,mean3,score,next,h1,h2,ite_true,ite_false,dite_true,
      dite_false,List.length_cons,E_rec,present,ind,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,fresh]
    constructor <;> linarith
  | some p =>
    have hb := hj p rfl
    by_cases ha : g.keep p j 1 = true
    · obtain ⟨hm,hk⟩ := g.keep_info p j 1 h1 ha
      have hh := value_hit _ _ (by simp) (g.inserted p j 1 h1 hb l hl)
      rw [List.length_map] at hh
      simp [bonus,flags,reward,mean3,score,next,h1,h2,ha,hk,hm,present,ind,fresh]
      constructor <;> linarith
    have hh' := Bool.eq_false_iff.mpr ha
    by_cases hu : g.keep p j (-1) = true
    · have hm := (g.keep_info p j (-1) h2 hu).1
      have hh := value_hit _ _ (by simp) (g.inserted p j (-1) h2 hb l hl)
      rw [List.length_map] at hh
      simp [bonus,flags,reward,mean3,score,next,h1,h2,hu,hh',hm,present,ind,fresh]
      constructor <;> linarith
    have hh := value_miss (g.mark p j) (l.map (g.mark p))
    rw [List.length_map] at hh
    simp [bonus,flags,reward,mean3,score,next,h1,h2,hu,hh',present,ind,fresh]
    constructor <;> linarith


def debt (l : List ι) (q : Queue ι) :=
  match l with
  | [] => (0:ℚ)
  | j::_ => g.adjacent j q

theorem debt_next (l : List ι) (j : ι) (q : Queue ι) (hj : before q j)
    (hl : ∀ k ∈ l, j < k) :
    mean3 (fun x => g.debt l (g.next j q x)) ≤
      (2*g.fresh l j q + g.linked j l * present q)/3 := by
  have h1 : (1:R) ≠ 0 := by decide
  have h2 : (-1:R) ≠ 0 := by decide
  cases l with
  | nil => simp [mean3,debt,fresh,linked]; cases q <;> simp
  | cons k l =>
    cases q with
    | none => simp [mean3,debt,next,present,adjacent,ind,h1,h2,fresh,linked]; split <;> norm_num
    | some p =>
      have he := g.apart (hj p rfl) (hl k (by simp))
      by_cases ha : g.keep p j 1 = true
      · have hk := (g.keep_info p j 1 h1 ha).2
        simp [mean3,debt,next,present,adjacent,ind,h1,h2,fresh,linked,he,ha,hk]
      simp [mean3,debt,next,present,adjacent,ind,h1,h2,fresh,linked,he,ha]
      split_ifs <;> norm_num <;> simp_all

def adjusted (l : List ι) (q : Queue ι) :=
  w * g.bonus l q - beta / 3 * g.debt l q

def points (j : ι) (q : Queue ι) (x : R) :=
  w*g.score j q x - beta*g.back j q x

/-- Average over the current site. The signed error term is nonnegative
in expectation as soon as the incoming pending probability is at most 2/3. -/
theorem local_bound (l : List ι) (j : ι) (q : Queue ι) (hj : before q j)
    (hl : ∀ k ∈ l, j < k) :
    w*g.bonus (j::l) q - beta/3 * g.debt (j::l) q +
        g.linked j l * (2/3 - present q) / 20 ≤
      mean3 (fun x => g.points j q x + (w*g.bonus l (g.next j q x)
        - beta/3 * g.debt l (g.next j q x))) := by
  have hh := (g.step l j q hj hl).1
  have hd := g.debt_next l j q hj hl
  have he : g.fresh l j q = g.linked j l * (1-present q) := by
    cases q <;> simp [fresh,present,ind]
  rw [he] at hh hd
  have hl' : 0 ≤ g.linked j l := by
    cases l with
    | nil => exact le_rfl
    | cons k l => simp [linked,ind]; split <;> norm_num
  have hp : 0 ≤ g.linked j l * (1-present q) := by
    cases q <;> simp [present,ind,hl']
  have h1 : (1:R) ≠ 0 := by decide
  have h2 : (-1:R) ≠ 0 := by decide
  simp only [mean3,points,back,h1,h2,ite_false,ite_true,debt,w,beta] at hh hd ⊢
  linarith

end Graph

end Pending

end Ternary

end UnitriangularModularDiameter.FixedModulus
