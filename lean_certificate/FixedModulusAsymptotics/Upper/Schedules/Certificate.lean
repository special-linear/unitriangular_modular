module

public import FixedModulusAsymptotics.Upper.Schedules.Replay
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

namespace Paths

open Binary

variable {d m : ℕ}


/-!
## A finite certificate for path costs

Each row of the table gives simultaneous upper bounds on suffix costs, one
per scale and input interface. It incorporates the potential directly into
these bounds. A transition need only dominate the new costs. This permits
discarding profiles dominated by another row. All certificate data, including
the indices of the successor rows, are checked below.
-/

structure Cert where
  modulus : ℕ
  a : ℕ
  b : ℕ
  scales : ℕ
  width : ℕ
  states : ℕ
  data : Array ℕ

namespace Cert

def read (m a b u d n : ℕ) (s : String) : Cert :=
  ⟨m,a,b,u,d,n,((s.splitToList Char.isWhitespace).filterMap String.toNat?).toArray⟩

variable (c : Cert)

def get (i : ℕ) := c.data[i]?.getD 0

def levels (i : ℕ) : List ℕ :=
  let v := c.get (2*c.scales+i)
  [v%32, v/32%32, v/1024%32].filter (· != 0)

def mag (x : ℕ) : ℕ := min (x % c.modulus) (c.modulus - x % c.modulus)

def base := 2*c.scales + c.width
def start := c.base + (c.modulus/2+1)*c.width*c.width

def route (x i j : ℕ) := c.get (c.base + (c.mag x*c.width+i)*c.width+j)
def potential (z u i : ℕ) := c.get (c.start + (z*c.scales+u)*c.width+i)

def edge (z x i : ℕ) :=
  c.get (c.start + c.states*c.scales*c.width +
    (z*(c.modulus/2+1)+c.mag x)*(c.scales+1)+i)

def shift (z x u : ℕ) : ℤ := (c.edge z x (u+1) : ℤ) - 100

def legal (z x u i j : ℕ) : Bool :=
  let y := c.get u * x
  let v := c.route y i j
  decide ((c.a : ℤ) * (v%16 : ℕ) + c.potential z u j ≤
    c.potential (c.edge z x 0) u i + c.shift z x u) &&
    replay c.modulus y 20 (c.levels i) (c.levels j) 0 (v%16) (v/16)

def total (n : ℕ) (f : ℕ → ℤ) := ((List.range n).map f).sum

def valid : Bool :=
  decide (2 ≤ c.modulus ∧ 0 < c.a ∧ 0 < c.scales ∧ 0 < c.width ∧ 0 < c.states) &&
  c.levels 0 == [1] &&
  (List.range c.scales).all (fun u =>
    c.get u * c.get (c.scales + u) % c.modulus == 1) &&
  (List.range c.states).all fun z =>
    (List.range c.scales).all (fun u => decide (c.potential z u 0 ≤ 100)) &&
    (List.range c.modulus).all fun x =>
      decide (c.edge z x 0 < c.states ∧ total c.scales (c.shift z x) ≤ c.b) &&
      (List.range c.scales).all fun u =>
        (List.range c.width).all fun i =>
          (List.range c.width).any fun j => c.legal z x u i j

theorem spec (h : c.valid = true) :
    (2 ≤ c.modulus ∧ 0 < c.a ∧ 0 < c.scales ∧ 0 < c.width ∧ 0 < c.states) ∧
    c.levels 0 = [1] ∧
    (∀ u < c.scales, c.get u * c.get (c.scales + u) % c.modulus = 1) ∧
    ∀ z < c.states, (∀ u < c.scales, c.potential z u 0 ≤ 100) ∧
      ∀ x < c.modulus, (c.edge z x 0 < c.states ∧ total c.scales (c.shift z x) ≤ c.b) ∧
        ∀ u < c.scales, ∀ i < c.width, ∃ j < c.width, c.legal z x u i j = true := by
  simpa only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, and_assoc] using h

theorem total_add (n : ℕ) (f g : ℕ → ℤ) :
    total n (fun i => f i + g i) = total n f + total n g := by
  unfold total
  induction List.range n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem minimum {n : ℕ} (hn : 0 < n) (f : ℕ → ℤ) :
    ∃ i < n, (n : ℤ) * f i ≤ total n f := by
  obtain ⟨i,hi,hle⟩ := Finset.exists_min_image (Finset.range n) f
    ⟨0,Finset.mem_range.mpr hn⟩
  refine ⟨i,Finset.mem_range.mp hi,?_⟩
  have aux (l : List ℕ) (hl : ∀ j ∈ l, j < n) : (l.length : ℤ) * f i ≤ (l.map f).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,List.map_cons,List.sum_cons]
      exact add_le_add (hle j (Finset.mem_range.mpr (hl j (by simp))))
        (ih fun k hk => hl k (by simp [hk]))
  simpa [total] using aux (List.range n) (fun _ => List.mem_range.mp)

theorem chains (h : c.valid = true) (xs : List (ZMod c.modulus)) :
    ∃ z < c.states, ∃ f : ℕ → ℤ, total c.scales f ≤ (c.b : ℤ)*xs.length ∧
      ∀ u < c.scales, ∀ i < c.width, ∃ n : ℕ,
        Chain c.modulus (c.get u) (c.levels i) xs n ∧
        (c.a : ℤ)*n ≤ (c.potential z u i : ℤ) + f u := by
  obtain ⟨⟨hm,_,_,_,hn⟩,_,_,hh⟩ := c.spec h
  let _ : NeZero c.modulus := ⟨by omega⟩
  induction xs with
  | nil =>
    refine ⟨0,hn,fun _ => 0,by simp [total],fun u _ i _ => ⟨0,.nil,by simp⟩⟩
  | cons x xs ih =>
    obtain ⟨z,hz,f,hf,hs⟩ := ih
    obtain ⟨⟨he,hp⟩,hl⟩ := (hh z hz).2 x.val x.val_lt
    refine ⟨_,he,fun u => f u + c.shift z x.val u,?_,?_⟩
    · rw [total_add,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact add_le_add hf hp
    intro u hu i hi
    obtain ⟨j,hj,hlegal⟩ := hl u hu i hi
    unfold legal at hlegal
    obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp hlegal
    have hc' := of_decide_eq_true hc
    have hw := replay_sound (by omega : 0 < c.modulus) hr
    rw [Nat.cast_mul,ZMod.natCast_zmod_val] at hw
    obtain ⟨n,hchain,hbound⟩ := hs u hu j hj
    refine ⟨_,.cons hw hchain,?_⟩
    rw [Nat.cast_add,mul_add]
    linarith

theorem cost (h : c.valid = true) (xs : List (ZMod c.modulus)) :
    ∃ (u : ZMod c.modulus) (n : ℕ), IsUnit u ∧ Chain c.modulus u [1] xs n ∧
      c.scales*c.a*n ≤ c.b*xs.length + c.scales*100 := by
  obtain ⟨⟨hm,_,hu,hi,_⟩,h1,hunit,hh⟩ := c.spec h
  obtain ⟨z,hz,f,hf,hs⟩ := c.chains h xs
  obtain ⟨u,hu',hmin⟩ := minimum hu f
  obtain ⟨n,hc,hn⟩ := hs u hu' 0 hi
  rw [h1] at hc
  refine ⟨_,n,?_,hc,?_⟩
  · have he := congrArg (Nat.cast (R := ZMod c.modulus)) (hunit u hu')
    simp at he
    exact IsUnit.of_mul_eq_one _ he
  have hmax := (hh z hz).1 u hu'
  have hb : (c.a : ℤ)*n ≤ 100 + f u := by omega
  have hh' := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg c.scales)
  have hc' : (c.scales : ℤ)*c.a*n ≤ (c.b : ℤ)*xs.length + c.scales*100 := by linarith
  exact_mod_cast hc'

end Cert

end Paths

end UnitriangularModularDiameter.FixedModulus
