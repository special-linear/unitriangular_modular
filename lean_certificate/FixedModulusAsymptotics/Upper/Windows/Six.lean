module

public meta import FixedModulusAsymptotics.Upper.Sweeps.Run
public import FixedModulusAsymptotics.Upper.Sweeps.Run
public meta import FixedModulusAsymptotics.Upper.Schedules.Replay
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

namespace Sweep

open Binary Finset

variable {d : ℕ}

local notation "I" => Fin (d+1)

local notation "G" => Unitriangular d 6

open Paths

namespace Six

abbrev R := ZMod 6

/-- Base-five tap programs indexed by input, desired visit and final magnitude. -/
def route (u v : ℕ) (x : R) : ℕ × ℕ :=
  (#[
  (2,71), (1,21), (2,46), (3,171),
  (4,1606), (3,356), (2,106), (3,231),
  (6,19906), (5,4281), (4,1156), (3,531),
  (100,0), (100,0), (100,0), (100,0),
  (2,71), (100,0), (1,21), (100,0),
  (100,0), (100,0), (100,0), (100,0),
  (100,0), (100,0), (100,0), (100,0),
  (100,0), (100,0), (100,0), (100,0),
  (2,46), (100,0), (100,0), (1,21)] : Array (ℕ × ℕ))[
    4*(3*(u-1)+(v-1))+mag x]?.getD (100,0)

def cost (u v : ℕ) (x : R) := (route u v x).1
def ok (u v : ℕ) (x : R) := replay 6 x.val 12 [u] [v] 0 (cost u v x) (route u v x).2

theorem flow {u v : ℕ} {x : R} (h : ok u v x = true) :
    Flow 6 [u] [v] 0 x (cost u v x) := by
  have hh := replay_sound (m := 6) (y := x.val) (by decide) h
  rwa [ZMod.natCast_zmod_val] at hh

def odd (a : R) := a.val%2
def carrier (a : R) := if a.val%3 = 0 then 3 else 1
def credit (a : R) := if a.val%3 = 0 then 20 else 0
def base (a : R) := if a.val%3 = 0 then 20 else 24
def on (a b : R) := decide (odd a ≠ odd b)
def flip (f : Bool) (r : R) := f || odd r == 1
def reserve (a b : R) := credit a + credit b + if on a b then 0 else 40

def next (h v r : R) := h+v*r
def val (h z r a b v : R) :=
  let H := next h v r
  let t := r-b*H
  2*fee b a v + charge 1 (z+v) + charge 1 (z+v) +
    cost (carrier H) (carrier h) t + cost (carrier H) (carrier h) t

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

theorem parity : ∀ a b r x y : R,
    odd x = (odd a + odd r)%2 →
    odd y = (odd b + (if (!on a b && odd r == 1) then 0 else odd r))%2 →
    on x y = flip (on a b) r := by native_decide

/-- Two scans, one allowed to toggle parity at the last odd position.
To the left of the toggle exactly one incoming phase is odd. -/
theorem local_choice : ∀ (a h z r : R) (toggle : Bool), a = 1 ∨ a = -1 →
    (toggle = false ∨ odd r = 1) →
    ∃ b v : R, (b = 1 ∨ b = -1) ∧ b*b = 1 ∧
    let H := next h v r
    ok (carrier H) (carrier h) (r-b*H) = true ∧
    odd H = (odd h + (if toggle then 0 else odd r))%2 ∧
    2*(credit H + val h z r a b v + 2*odd h) ≤
      base r + 2*credit h + (if toggle then 40 else 0) := by native_decide

def P (l : List R) (f : Bool) : Bool × ℕ :=
  l.foldr (fun r z => (flip z.1 r, z.2+(base r - if z.1 then 2 else 0))) (f,0)

theorem last (l : List R) (r : R) (f : Bool) :
    (P (l++[r]) f).2 = (P l (flip f r)).2 + (base r - if f then 2 else 0) := by
  induction l with
  | nil => simp [P]; rfl
  | cons a l ih =>
    have he (l : List R) : (P (l++[r]) f).1 = (P l (flip f r)).1 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        change flip (P (l++[r]) f).1 a = flip (P l (flip f r)).1 a
        rw [ih]
    simp only [List.cons_append]
    change (P (l++[r]) f).2 + (base a - if (P (l++[r]) f).1 then 2 else 0) =
      (P l (flip f r)).2 + (base a - if (P l (flip f r)).1 then 2 else 0) + _
    rw [ih,he]
    omega

def Scan (g : G) (p i j : I) (Y : I → R) (a : R) (n : ℕ) :=
  Run g p i j Y a 1 (carrier (Y i)) (carrier (Y i)) n

theorem tandem (g : G) (p i j : I) (k : ℕ) (hg : Head g p k)
    (hi : i ≤ p) (hj : p < j) (Y Z : I → R) (hy : Clean g p Y) (hz : Clean g p Z)
    (a c : R) (ha : a = 1 ∨ a = -1) (hc : c = 1 ∨ c = -1) :
    ∃ n l, Scan g p i j Y a n ∧ Scan g p i j Z c l ∧
      n+l ≤ 4*(k*budget 6 k) + (P (win p j (matrix g i)) (on (Y i) (Z i))).2 +
        reserve (Y i) (Z i) := by
  induction j using Fin.induction generalizing Y Z a c with
  | zero => simp at hj
  | succ e ih =>
    have he : e.succ.val = e.castSucc.val + 1 := rfl
    by_cases h : p < e.castSucc
    · let r := matrix g i e.castSucc
      let F := on (Y i) (Z i)
      let T := !F && odd r == 1
      obtain ⟨b,v,hb,hb',h1,ho,hv⟩ :=
        local_choice a (Y i) (Y e.castSucc) r false ha (.inl rfl)
      obtain ⟨d,w,hd,hd',h2,ho',hw⟩ :=
        local_choice c (Z i) (Z e.castSucc) r T hc (by unfold T; by_cases h : odd r = 1 <;> simp [h])
      have state : on (next (Y i) v r) (next (Z i) w r) = flip F r :=
        parity _ _ _ _ _ ho ho'
      obtain ⟨n,l,hn,hl,hs⟩ := ih h _ _ (clean_inc hy h v) (clean_inc hz h w) b d hb hd
      unfold Scan at *
      refine ⟨_,_,hn.add hi h hb' (flow h1) (flow h1) a,hl.add hi h hd' (flow h2) (flow h2) c,?_⟩
      change n + val (Y i) (Y e.castSucc) r a b v + (l + val (Z i) (Z e.castSucc) r c d w) ≤ _
      rw [win_end _ _ h,last]
      have hY : inc g e Y v i = next (Y i) v r := rfl
      have hZ : inc g e Z w i = next (Z i) w r := rfl
      unfold reserve at hs ⊢
      rw [hY,hZ,state] at hs
      have hout : (if F then 2 else 0) ≤ 2*odd (Y i)+2*odd (Z i) := by
        unfold F on; split
        · rename_i h; rw [decide_eq_true_eq] at h; omega
        omega
      have hb0 : 20 ≤ base r := by unfold base; split <;> decide
      have pay : (if T then 40 else 0) + (if flip F r then 0 else 40) ≤ (if F then 0 else 40) := by
        unfold T flip; cases F <;> cases h : (odd r == 1) <;> decide
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      simp only [F,r] at hs hw hv pay hout hb0 ⊢
      omega
    exact ⟨_,_,Run.init _ _ _ _ _ hg (by omega) _ _ _ hy _ _,
      Run.init _ _ _ _ _ hg (by omega) _ _ _ hz _ _,by omega⟩

end Six

end Sweep

end UnitriangularModularDiameter.FixedModulus
