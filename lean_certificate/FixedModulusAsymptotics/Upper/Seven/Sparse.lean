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

local notation "G" => Unitriangular d 7

open Paths

namespace Sparse

abbrev R := ZMod 7

/-- Base-five tap programs indexed by input, desired visit and final magnitude. -/
def route (u v : ℕ) (x : R) : ℕ × ℕ :=
  (#[
  (2,71), (1,21), (2,46), (3,171),
  (4,1606), (3,356), (2,106), (3,231),
  (6,39281), (5,8031), (4,1781), (3,531),
  (6,39281), (3,531), (5,8031), (4,1781),
  (2,71), (3,171), (1,21), (2,46),
  (4,1606), (3,231), (3,356), (2,106),
  (4,1606), (2,106), (3,231), (3,356),
  (6,39281), (4,1781), (3,531), (5,8031),
  (2,71), (2,46), (3,171), (1,21)] : Array (ℕ × ℕ))[
    4*(3*(u-1)+(v-1))+mag x]?.getD (100,0)

def cost (u v : ℕ) (x : R) := (route u v x).1
def ok (u v : ℕ) (x : R) := replay 7 x.val 12 [u] [v] 0 (cost u v x) (route u v x).2

theorem flow {u v : ℕ} {x : R} (h : ok u v x = true) :
    Flow 7 [u] [v] 0 x (cost u v x) := by
  have hh := replay_sound (m := 7) (y := x.val) (by decide) h
  rwa [ZMod.natCast_zmod_val] at hh

def nz (x : R) : ℕ := if x = 0 then 0 else 1
def image (x : R) := 2*charge 1 x + charge 1 (4*x)

/-- The largest mixed price of the image is 8/3, so the
surcharge at a visible site may be taken to be three. -/
theorem control : ∀ h z r : R, ∃ v : R, v*v = 1 ∧
    let l := r-v*(h+v*r)
    let u := mag (h+v*r)
    let w := mag h
    (w = 0 ∧ l = 0 ∧ 3+image (z+v) ≤ 11 + 9*nz r) ∨
    (ok u w l = true ∧ 3+image (z+v)+3*cost u w l ≤ 11 + 9*nz r) := by
  native_decide

theorem step (h z r : R) :
    ∃ (v : R) (n : ℕ), v*v = 1 ∧ Flow 7 [mag (h+v*r)] [mag h] 0 (r-v*(h+v*r)) n ∧
      3 + image (z+v) + 3*n ≤ 11+9*nz r := by
  obtain ⟨v,hv,hh⟩ := control h z r
  rcases hh with ⟨hw,hl,hc⟩|⟨ho,hc⟩
  · refine ⟨v,0,hv,?_,by omega⟩
    rw [hw,hl]
    exact .mark (Or.inl (by decide)) .stop
  exact ⟨_,_,hv,flow ho,hc⟩

theorem unit : ∀ b a : R, b*b = 1 → a*a = 1 → fee b a b = 1 := by native_decide

def price (g : G) (p i j : I) (k : ℕ) :=
  11*(j.val-p.val-1) + 9*((win p j (matrix g i)).map nz).sum + 3*(k*budget 7 k)

theorem scan (g : G) (p i j : I) (k : ℕ) (hg : Head g p k) (hi : i ≤ p) (hj : p < j)
    (Y : I → R) (hy : Clean g p Y) (a : R) (ha : a*a=1) :
    ∃ V x n t, Stage g p j Y a V x n ∧ Walk (win p j (matrix (g*V) i)) (mag (Y i)) t ∧
      3*(n+t) + ((win p j x).map image).sum ≤ price g p i j k := by
  induction j using Fin.induction generalizing Y a with
  | zero => simp at hj
  | succ e ih =>
    have he : e.succ.val = e.castSucc.val+1 := rfl
    by_cases h : p < e.castSucc
    · obtain ⟨v,l,hv,hf,hc⟩ := step (Y i) (Y e.castSucc) (matrix g i e.castSucc)
      obtain ⟨V,x,n,t,hs,hw,hb⟩ := ih h _ (clean_inc hy h v) v hv
      obtain ⟨W,hs',hr,hx⟩ := extend hi h hv hs a
      refine ⟨W,x,_,t+l,hs',?_,?_⟩
      · rw [hr]; exact hw.add hf
      rw [hx,unit _ _ hv ha,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
      unfold price at hb ⊢
      rw [win_end _ _ h,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
      omega
    obtain ⟨V,x,hs⟩ := start g p e.succ k hg (by omega) a Y hy
    refine ⟨V,x,_,0,hs,?_,?_⟩
    · rw [List.length_eq_zero_iff.mp (show (win p e.succ (matrix (g*V) i)).length = 0 by
        rw [win_length]; omega)]
      exact ⟨mag (Y i),fun _ _ h => by simpa using h⟩
    rw [List.length_eq_zero_iff.mp (show (win p e.succ x).length = 0 by rw [win_length]; omega)]
    simp only [List.map_nil,List.sum_nil,price]; omega

private theorem mixed (l : List R) : ∃ c a : R, a*c=1 ∧
    3*((l.map fun x => charge 1 (c*x)).sum) ≤ (l.map image).sum := by
  let f (c : R) (t : List R) := (t.map fun x => charge 1 (c*x)).sum
  have he : 2*f 1 l + f 4 l = (l.map image).sum := by
    induction l with
    | nil => simp [f]
    | cons x l ih =>
      simp only [f,List.map_cons,List.sum_cons,image,one_mul] at ih ⊢
      omega
  by_cases h : f 1 l ≤ f 4 l
  · exact ⟨1,1,by decide,show 3*f 1 l ≤ _ by omega⟩
  exact ⟨4,2,by decide,show 3*f 4 l ≤ _ by omega⟩

theorem paired (g : G) (p i j : I) (k : ℕ) (hg : Head g p k) (hi : i ≤ p) (hj : p < j)
    (ht : Tail j.val g) :
    ∃ (H : G) (z t b : ℕ), Tail (j.val-1) H ∧
      (∀ a ≤ p, matrix g a = (1 : SquareMatrix d 7) a → matrix H a = (1 : SquareMatrix d 7) a) ∧
      Chain 7 1 [b] (win p j (matrix H i)) t ∧ 3*(z+t) ≤ price g p i j k + 42 ∧
      ∀ l, Cost H l → Cost g (l+z) := by
  have hy : Clean g p (C g j) :=
    fun l hl hlg => by simp [C,hlg,Matrix.one_apply_ne (hl.trans_lt hj).ne]
  obtain ⟨V,x,n,t,hs,hw,hb⟩ := scan g p i j k hg hi hj _ hy 1 (by decide)
  obtain ⟨c,a,ha,hc⟩ := mixed (win p j x)
  obtain ⟨U,hf,ht',hu,hcol⟩ := column_word p j hj (fun l => c*x l)
    (fun l hl => by rw [hs.pre l hl,mul_zero]) 1 a (by decide)
  have he : win p j (fun l => c*x l) = (win p j x).map (fun y => c*y) := by
    simp [win,List.map_ofFn,Function.comp_def]
  rw [he,List.map_map] at hu
  simp only [← mul_assoc,ha] at hcol
  obtain ⟨H,htH,hsame,hfixed,hcost⟩ := hs.close hj ht hf ht' hu hcol
  obtain ⟨b,hb'⟩ := hw.finish
  refine ⟨H,_,t,b,htH,hfixed,by rwa [hsame i hi],?_,hcost⟩
  simp only [Function.comp_def]
  split <;> omega

end Sparse

end Sweep

end UnitriangularModularDiameter.FixedModulus
