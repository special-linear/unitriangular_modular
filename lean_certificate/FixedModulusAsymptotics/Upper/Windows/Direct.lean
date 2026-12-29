module

public meta import FixedModulusAsymptotics.Upper.Windows.Mix
public import FixedModulusAsymptotics.Upper.Windows.Mix
public meta import FixedModulusAsymptotics.Upper.Windows.Six
public import FixedModulusAsymptotics.Upper.Windows.Six
public meta import FixedModulusAsymptotics.Upper.Windows.Eight
public import FixedModulusAsymptotics.Upper.Windows.Eight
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

variable {d m : ℕ}


open Paths
structure Program where
  visits : List ℕ
  left : ℕ
  p : ℕ
  right : ℕ
  q : ℕ

def Valid (m u : ℕ) [NeZero m] (f : ZMod m → ZMod m → Program) :=
  (∀ a b, let z := f a b
    replay m a.val 12 [u] z.visits 0 z.left z.p = true ∧
    replay m b.val 12 z.visits [u] 0 z.right z.q = true ∧ z.left ≤ 8) ∧
  (∀ a, (f a 0).visits = [u])

def pairCost (f : ZMod m → ZMod m → Program) (x : Pair m) :=
  (f x.1 x.2).left + (f x.1 x.2).right

variable [NeZero m]

theorem Valid.direct {u : ℕ} {f : ZMod m → ZMod m → Program} (h : Valid m u f)
    (l : List (ZMod m)) {a : List (ZMod m)} {t : ℕ} (ht : Chain m 1 [u] a t) :
    ∃ n, Chain m 1 [u] (l++a) n ∧ n ≤ tally (pairCost f) l + t + 8 := by
  match l with
  | [] => exact ⟨_,ht,by simp [tally]⟩
  | [x] =>
    obtain ⟨hx,_,hn⟩ := h.1 x 0
    have h1 := replay_sound (NeZero.pos m) hx
    rw [ZMod.natCast_zmod_val,h.2] at h1
    exact ⟨(f x 0).left+t,.cons (by rwa [one_mul]) ht,by simp [tally]; omega⟩
  | x::y::xs =>
    obtain ⟨hx,hy,_⟩ := h.1 x y
    have h1 := replay_sound (NeZero.pos m) hx
    have h2 := replay_sound (NeZero.pos m) hy
    rw [ZMod.natCast_zmod_val] at h1 h2
    obtain ⟨n,hc,hn⟩ := Valid.direct h xs ht
    refine ⟨_,.cons (l := (f x y).left) (by rwa [one_mul])
      (.cons (l := (f x y).right) (by rwa [one_mul]) hc),?_⟩
    simp only [tally,pairCost]
    omega


def programs6_1 : Array Program := #[
  ⟨[1],2,71,2,71⟩,
  ⟨[1],2,71,1,21⟩,
  ⟨[1],2,71,2,46⟩,
  ⟨[1],2,71,3,171⟩,
  ⟨[1],1,21,2,71⟩,
  ⟨[1],1,21,1,21⟩,
  ⟨[1],1,21,2,46⟩,
  ⟨[1],1,21,3,171⟩,
  ⟨[1],2,46,2,71⟩,
  ⟨[1],2,46,1,21⟩,
  ⟨[1],2,46,2,46⟩,
  ⟨[1,2],2,546,2,221⟩,
  ⟨[1],3,171,2,71⟩,
  ⟨[1],3,171,1,21⟩,
  ⟨[1],3,171,2,46⟩,
  ⟨[1,2],3,1171,2,221⟩]

def prog6_1 (a b : ZMod 6) : Program :=
  programs6_1[4 * mag a + mag b]?.getD ⟨[],0,0,0,0⟩

theorem check6_1 : Valid 6 1 prog6_1 := by unfold Valid; native_decide

def programs8_1 : Array Program := #[
  ⟨[1],2,71,2,71⟩,
  ⟨[1],2,71,1,21⟩,
  ⟨[1],2,71,2,46⟩,
  ⟨[1],2,71,3,171⟩,
  ⟨[1],2,71,4,796⟩,
  ⟨[1],1,21,2,71⟩,
  ⟨[1],1,21,1,21⟩,
  ⟨[1],1,21,2,46⟩,
  ⟨[1],1,21,3,171⟩,
  ⟨[1],1,21,4,796⟩,
  ⟨[1],2,46,2,71⟩,
  ⟨[1],2,46,1,21⟩,
  ⟨[1],2,46,2,46⟩,
  ⟨[1,2],2,546,2,221⟩,
  ⟨[1,2],2,546,3,1046⟩,
  ⟨[1],3,171,2,71⟩,
  ⟨[1],3,171,1,21⟩,
  ⟨[1],3,171,2,46⟩,
  ⟨[1,2],3,1171,2,221⟩,
  ⟨[1,3],3,2671,2,221⟩,
  ⟨[1],4,796,2,71⟩,
  ⟨[1],4,796,1,21⟩,
  ⟨[1],4,796,2,46⟩,
  ⟨[1,2],4,4296,2,221⟩,
  ⟨[1,3],4,5796,2,221⟩]

def prog8_1 (a b : ZMod 8) : Program :=
  programs8_1[5 * mag a + mag b]?.getD ⟨[],0,0,0,0⟩

theorem check8_1 : Valid 8 1 prog8_1 := by unfold Valid; native_decide

def programs8_3 : Array Program := #[
  ⟨[3],2,71,2,71⟩,
  ⟨[3],2,71,3,171⟩,
  ⟨[3],2,71,2,46⟩,
  ⟨[3],2,71,1,21⟩,
  ⟨[3],2,71,4,796⟩,
  ⟨[3],3,171,2,71⟩,
  ⟨[3,2],3,1171,2,346⟩,
  ⟨[3],3,171,2,46⟩,
  ⟨[3],3,171,1,21⟩,
  ⟨[3,1],3,2671,2,221⟩,
  ⟨[3],2,46,2,71⟩,
  ⟨[3,2],2,546,2,346⟩,
  ⟨[3],2,46,2,46⟩,
  ⟨[3],2,46,1,21⟩,
  ⟨[3,2],2,546,3,1671⟩,
  ⟨[3],1,21,2,71⟩,
  ⟨[3],1,21,3,171⟩,
  ⟨[3],1,21,2,46⟩,
  ⟨[3],1,21,1,21⟩,
  ⟨[3],1,21,4,796⟩,
  ⟨[3],4,796,2,71⟩,
  ⟨[3,2],4,4296,2,346⟩,
  ⟨[3],4,796,2,46⟩,
  ⟨[3],4,796,1,21⟩,
  ⟨[3,1],4,5796,2,221⟩]

def prog8_3 (a b : ZMod 8) : Program :=
  programs8_3[5 * mag a + mag b]?.getD ⟨[],0,0,0,0⟩

theorem check8_3 : Valid 8 3 prog8_3 := by unfold Valid; native_decide

def Six.both (x : Pair 6) := Six.base x.1 + Six.base x.2 -
  if Six.flip false x.1 || Six.flip false x.2 then 4 else 0
def Six.price (x : Pair 6) := 44*pairCost prog6_1 x + Six.both x
def Eight.price (x : Pair 8) :=
  pairCost prog8_1 x + pairCost prog8_3 x + (10+2*Eight.odd x.1) + (10+2*Eight.odd x.2)

def Six.window : Window 6 := ⟨Six.price,52,246,by decide,by unfold Test; native_decide,by native_decide⟩
def Eight.window : Window 8 := ⟨Eight.price,6,31,by decide,by unfold Test; native_decide,by native_decide⟩

end Sweep

end UnitriangularModularDiameter.FixedModulus
