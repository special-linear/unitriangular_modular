module

public import FixedModulusAsymptotics.Upper.Radix.MeanGraph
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


namespace Radix

open Paths


namespace P5

abbrev U := Fin 9
abbrev J := Fin 81
abbrev X := Fin 10
abbrev Row := Fin 66662

def mag (a : R) : X := ⟨min a.val (19-a.val),by omega⟩
def letter (u : U) (x : R) := mag (((u.val+1 : ℕ) : R)*x)
def mul (u v : U) : U := ⟨((letter u ((v.val+1 : ℕ) : R)).val+8)%9,by omega⟩

/-- The order on the 81 interfaces consists of singletons and then
ordered pairs with distinct entries. -/
def index (S : List ℕ) : J :=
  let a := S.headD 0
  let b := S.tail.headD 0
  ⟨(if b = 0 then a-1 else 9+8*(a-1)+(if a < b then b-2 else b-1)) % 81,by omega⟩

structure Local where
  data : Array ℕ

namespace Local

def read (s : String) : Local :=
  ⟨((s.splitToList Char.isWhitespace).filterMap String.toNat?).toArray⟩

variable (c : Local)

def get (i : ℕ) := c.data[i]?.getD 0
def levels (i : J) : List ℕ :=
  let n := c.get i.val
  if n < 32 then [n] else [n%32,n/32]
def rotate (u : U) (i : J) : J :=
  ⟨c.get (81+81*u.val+i.val) % 81,by omega⟩
def undo (u : U) (i : J) : J :=
  ⟨c.get (810+81*u.val+i.val) % 81,by omega⟩
def program (x : X) (i j : J) := c.get (1539+(81*x.val+i.val)*81+j.val)
def ranked (x : X) (i k : J) := c.get (67149+(81*x.val+i.val)*81+k.val)
def dest (x : X) (i k : J) : J := ⟨c.ranked x i k % 81,by omega⟩
def fee (x : X) (i k : J) := c.ranked x i k / 81

def Labels : Prop :=
  c.levels 0 = [1] ∧
  (∀ i, index (c.levels i) = i) ∧
  (∀ u i, c.rotate u (c.undo u i) = i) ∧
  (∀ u v i, c.rotate (mul u v) i = c.rotate v (c.rotate u i)) ∧
  (∀ u : U, ∀ a : R, letter u (a * ((((u.val+1 : ℕ) : R))⁻¹)) = mag a) ∧
  (∀ u : U, ∀ a : R, ((a * ((((u.val+1 : ℕ) : R))⁻¹))) * (((u.val+1 : ℕ) : R)) = a) ∧
  (∀ u : U, ∀ a : R, (a * (((u.val+1 : ℕ) : R))) * ((((u.val+1 : ℕ) : R))⁻¹) = a)

def Programs : Prop :=
  (∀ (a : R) (i j : J), let p := c.program (mag a) i j
    p%16 ≤ 9 → replay 19 a.val 16 (c.levels i) (c.levels j) 0 (p%16) (p/16) = true) ∧
  (∀ (u : U) (a : R) (i k : J),
    let b := letter u a
    let l := c.fee b (c.rotate u i) k
    l ≤ 9 → c.program (mag a) i (c.undo u (c.dest b (c.rotate u i) k)) % 16 = l)

theorem flow (hp : c.Programs) (u : U) (a : R) (i k : J)
    (hl : c.fee (letter u a) (c.rotate u i) k ≤ 9) :
    Flow 19 (c.levels i) (c.levels (c.undo u (c.dest (letter u a) (c.rotate u i) k)))
      0 a (c.fee (letter u a) (c.rotate u i) k) := by
  have he := hp.2 u a i k hl
  have ht := replay_sound (by decide : 0 < 19) (hp.1 _ _ _ (he.le.trans hl))
  rw [ZMod.natCast_zmod_val,he] at ht
  exact ht

end Local

/-- The profile table packs each pair of profile values into a base-nine
digit pair. Each arc occupies four base-90 digits. -/
structure Book where
  loc : Local
  rows : Array ℕ
  edges : Array ℕ

namespace Book

def read (c : Local) (s : String) : Book :=
  let data := (s.replace "\r" "").toUTF8
  let get (i : ℕ) := (data[i]?.getD 33).toNat - 33
  let rows := Array.ofFn fun i : Fin (66662*81) =>
    let n := get (82*(i.val/81)+(i.val%81)/2)
    if i.val%81%2 = 0 then n%9 else n/9
  let edges := Array.ofFn fun i : Fin (66662*10) =>
    let j := 82*(i.val/10)+41+4*(i.val%10)
    get j + 90*(get (j+1) + 90*(get (j+2) + 90*get (j+3)))
  ⟨c,rows,edges⟩

variable (b : Book)
def row (s : Row) (i : J) := b.rows[81*s.val+i.val]?.getD 0
def edge (s : Row) (x : X) := b.edges[10*s.val+x.val]?.getD 0
def target (s : Row) (x : X) : Row := ⟨(b.edge s x/100)%66662,by omega⟩
def turn (s : Row) (x : X) : U := ⟨(b.edge s x/10)%10%9,by omega⟩
def price (s : Row) (x : X) := b.edge s x%10

def validRow (s : Row) : Bool :=
  (List.finRange 81).all (fun i => decide (b.row s i ≤ 8)) &&
  (List.finRange 10).all fun x =>
    let s' := b.target s x
    let u := b.turn s x
    let p := b.price s x
    (List.finRange 81).all fun i =>
      let limit := p + b.row s' (b.loc.rotate u i)
      (List.finRange 81).any fun k =>
        let l := b.loc.fee x i k
        decide (l ≤ 9 ∧ l + b.row s (b.loc.dest x i k) ≤ limit)

def valid : Bool :=
  (List.finRange 81).all (fun i => b.row 0 i == 0) &&
  (List.range 66662).all fun s => b.validRow ⟨s%66662,by omega⟩

theorem spec (hv : b.valid = true) :
    (∀ i, b.row 0 i = 0) ∧ (∀ s i, b.row s i ≤ 8) ∧
    ∀ s x i, ∃ k, b.loc.fee x i k ≤ 9 ∧
      b.loc.fee x i k + b.row s (b.loc.dest x i k) ≤
        b.price s x + b.row (b.target s x) (b.loc.rotate (b.turn s x) i) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    beq_iff_eq,List.mem_range,validRow,decide_eq_true_eq,List.any_eq_true,true_and] at hv
  refine ⟨hv.1,?_,?_⟩
  · intro s
    have h := (hv.2 s.val s.isLt).1
    rwa [show (⟨s.val%66662,by omega⟩ : Row) = s from Fin.ext (Nat.mod_eq_of_lt s.isLt)] at h
  intro s
  have h := (hv.2 s.val s.isLt).2
  rwa [show (⟨s.val%66662,by omega⟩ : Row) = s from Fin.ext (Nat.mod_eq_of_lt s.isLt)] at h

end Book

end P5

end Radix

end UnitriangularModularDiameter.FixedModulus
